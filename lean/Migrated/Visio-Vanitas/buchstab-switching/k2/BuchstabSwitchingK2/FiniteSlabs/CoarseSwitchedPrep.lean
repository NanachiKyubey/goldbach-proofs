import BuchstabSwitchingK2.FiniteSlabs.CoarseOrdinarySoundness
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge
import BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Coarse-Step Plain-Linear Switched Soundness (`CoarseSwitchedSoundness.lean`)

Proves `coarseSwitchedHiDP_sound`: for every self-verified coarse plain-linear cell `c`
(`checkCoarseCellDP gs trajs envTab c = true`) with `300 ≤ c.zBin * c.step` and `c.b ≤ 57600`,
and every even `N` with `c.a ≤ Real.log N ≤ c.b`, the switched triple sum
`OrdinaryBudget.switchedTripleSum .linear N Z Y` is upper-bounded under pure GRH
(`CitedPremises.UpstreamGRHPremise`) by
`((mainHi + remHi + c.swEndHi : ℝ) / SCALE) * (modeVolumeX .linear N * sieveVolume N Z)`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical
open Complex MeasureTheory Set

lemma ceilDiv_nonneg_local {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ ceilDiv a b := by
  have hS : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) := div_nonneg (by exact_mod_cast ha) hS.le
  have h2 := h1.trans (le_ceilDiv_real a hb)
  exact_mod_cast h2

lemma nonneg_of_div_scale_nonneg {z : ℤ} (h : (0 : ℝ) ≤ (z : ℝ) / (SCALE : ℝ)) : (0 : ℤ) ≤ z := by
  have hS := SCALE_real_pos
  have h1 : (0 : ℝ) ≤ (z : ℝ) := by
    have hmul := mul_nonneg h hS.le
    rwa [div_mul_cancel₀ _ hS.ne'] at hmul
  exact_mod_cast h1

/-! ## 1. Asymptotic Prime-Sum Enclosures (`harmonicsHiU`, `pMomCeil10`, `pMomFloor10`) -/

/-- Convenience bound `20 ^ k ≤ Real.exp (3 * k)` from `floorExpLe8_eq 3`. -/
lemma twenty_pow_le_exp_three_mul (k : ℕ) : (20 : ℝ) ^ k ≤ Real.exp ((3 * k : ℕ) : ℝ) := by
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    have hfl := Nat.floor_le (Real.exp_pos (3 : ℝ)).le
    have hfe := floorExpLe8_eq 3 (by decide)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num] at hfl ⊢
    rw [hfe] at hfl; simpa [floorExpLe8] using hfl
  calc (20 : ℝ) ^ k ≤ (Real.exp 3) ^ k := pow_le_pow_left₀ (by norm_num) h20 k
    _ = Real.exp ((3 * k : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

/-- For `x ≥ 30`, `Real.exp (-x) ≤ 1 / (20 : ℝ) ^ 10` (`< 10⁻¹³`). -/
lemma exp_neg_le_of_ge_30 {x : ℝ} (hx : 30 ≤ x) : Real.exp (-x) ≤ 1 / (20 : ℝ) ^ 10 := by
  have h1 : (20 : ℝ) ^ 10 ≤ Real.exp x := by
    have h2 := twenty_pow_le_exp_three_mul 10
    exact h2.trans (Real.exp_le_exp.mpr (by push_cast; linarith))
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) h1

/-- For `u ≥ 60`, `(u + 2) * Real.exp (-u / 2) ≤ 62 / (20 : ℝ) ^ 10` (`< 10⁻¹¹`). -/
lemma linear_exp_neg_half_le_of_ge_60 {u : ℝ} (hu : 60 ≤ u) :
    (u + 2) * Real.exp (-u / 2) ≤ 62 / (20 : ℝ) ^ 10 := by
  have hanti := log_mul_exp_neg_half_antitone (x := 62) (y := u + 2) (by norm_num) (by linarith)
  have he1 : Real.exp (-u / 2) = Real.exp (-(u + 2) / 2) * Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(62 : ℝ) / 2) * Real.exp 1 = Real.exp (-30) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have h3 := exp_neg_le_of_ge_30 (x := 30) le_rfl
  calc (u + 2) * Real.exp (-u / 2)
      = ((u + 2) * Real.exp (-(u + 2) / 2)) * Real.exp 1 := by rw [he1]; ring
    _ ≤ (62 * Real.exp (-(62 : ℝ) / 2)) * Real.exp 1 := mul_le_mul_of_nonneg_right hanti (Real.exp_pos _).le
    _ = 62 * Real.exp (-30) := by rw [mul_assoc, he2]
    _ ≤ 62 * (1 / (20 : ℝ) ^ 10) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 62 / (20 : ℝ) ^ 10 := by ring

/-- Exact reciprocal prime-sum bound matching `harmonicsHiU aU bU` for `60 ≤ aU / 100000 ≤ bU / 100000`. -/
theorem sum_inv_primes_Ioc_le_harmonicsHiU
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {aU bU : ℕ} (ha60 : 6000000 ≤ aU) (hab : aU ≤ bU) (hb_ratio : bU ≤ 2 ^ 20 * aU) :
    let u : ℝ := (aU : ℝ) / 100000
    let v : ℝ := (bU : ℝ) / 100000
    (∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤
      (harmonicsHiU aU bU : ℝ) / (SCALE : ℝ) := by
  intro u v
  have hS := SCALE_real_pos
  have hu60 : (60 : ℝ) ≤ u := by
    dsimp [u]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 60 * 100000 ≤ aU)
  have huv : u ≤ v := div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)
  have hv0 : 0 ≤ v := by linarith
  have hPsi : PsiSchoenfeldBound19 := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  have hlam := (abs_le.mp (abs_sum_vonMangoldt_div_sub_log_div_le_of_psi hPsi (by linarith) huv)).2
  have hle_lam :
      (∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ)) ≤
        ∑ m ∈ Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v)),
          ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) := by
    have hfl_ge2 : 2 ≤ Nat.floor (Real.exp u) := Nat.le_floor (by
      have := twenty_pow_le_exp_three_mul 1
      exact (show (2 : ℝ) ≤ (20 : ℝ) ^ 1 by norm_num).trans (this.trans (Real.exp_le_exp.mpr (by push_cast; linarith))))
    have heq : (∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ)) =
        ∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      field_simp [hlp]
    rw [heq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime _) fun m hm _ => ?_
    have hm2 : 2 < m := lt_of_le_of_lt hfl_ge2 (Finset.mem_Ioc.mp hm).1
    have hpos : (0 : ℝ) < (m : ℝ) * Real.log (m : ℝ) :=
      mul_pos (by exact_mod_cast (by omega : 0 < m)) (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hpos.le
  have herr_le :
      (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) +
        6 / (u * Real.exp u) ≤ 1 / (SCALE : ℝ) := by
    have hv_nn : 0 ≤ (v + 6) * Real.exp (-(v / 2)) := mul_nonneg (by linarith) (Real.exp_pos _).le
    have h1 : (3 * u + 6) * Real.exp (-(u / 2)) = 3 * ((u + 2) * Real.exp (-u / 2)) := by
      rw [neg_div]; ring
    have h2 : (3 * u + 6) * Real.exp (-(u / 2)) ≤ 3 * (62 / (20 : ℝ) ^ 10) := by
      rw [h1]; exact mul_le_mul_of_nonneg_left (linear_exp_neg_half_le_of_ge_60 hu60) (by norm_num)
    have h3 : 6 / (u * Real.exp u) ≤ 6 / (60 * (20 : ℝ) ^ 10) := by
      have hexp : (20 : ℝ) ^ 10 ≤ Real.exp u :=
        (twenty_pow_le_exp_three_mul 10).trans (Real.exp_le_exp.mpr (by push_cast; linarith))
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul hu60 hexp (by positivity) (by linarith))
    have hnum : (199 / 5000 : ℝ) * (3 * (62 / (20 : ℝ) ^ 10)) + 6 / (60 * (20 : ℝ) ^ 10) ≤ 1 / (SCALE : ℝ) := by
      unfold SCALE; norm_num
    nlinarith
  have hlog_eq : Real.log (v / u) = Real.log ((bU : ℝ) / (aU : ℝ)) := by
    dsimp [u, v]; rw [div_div_div_cancel_right₀ (by norm_num : (100000 : ℝ) ≠ 0)]
  have hlog_mem := (logRatI_mem_of_le (by omega : 0 < aU) hab hb_ratio).2
  have hcast : (harmonicsHiU aU bU : ℝ) / (SCALE : ℝ) = ((logRatI bU aU).hi : ℝ) / (SCALE : ℝ) + 1 / (SCALE : ℝ) := by
    unfold harmonicsHiU; push_cast; ring
  linarith

/-- Same reciprocal prime-sum bound for `Finset.Icc ⌈e^u⌉ ⌊e^v⌋` (inclusive lower endpoint,
    used for `p ∈ [e^{lo/2}, e^{hi/2}]` in `computeEnvAlpha1U_sound`!). -/
theorem sum_inv_primes_Icc_le_log_add_inv_scale
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {u v : ℝ} (hu60 : 60 ≤ u) (huv : u ≤ v) :
    (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp v))).filter (fun p : ℕ => p.Prime ∧ Real.exp u ≤ (p : ℝ)),
        (1 : ℝ) / (p : ℝ)) ≤
      Real.log (v / u) + 1 / (SCALE : ℝ) := by
  have hv0 : 0 ≤ v := by linarith
  have hPsi : PsiSchoenfeldBound19 := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  have hlam := (abs_le.mp (abs_sum_vonMangoldt_div_sub_log_div_le_of_psi hPsi (by linarith) huv)).2
  set S : Finset ℕ := (Finset.Icc 2 (Nat.floor (Real.exp v))).filter (fun p : ℕ => p.Prime ∧ Real.exp u ≤ (p : ℝ))
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hA_ge : (20 : ℝ) ^ 10 ≤ (A : ℝ) := by
    have h1 : (20 : ℝ) ^ 10 + 1 ≤ Real.exp u := by
      have h20 : (20 : ℝ) ^ 20 ≤ Real.exp u :=
        (twenty_pow_le_exp_three_mul 20).trans (Real.exp_le_exp.mpr (by
          have : ((3 * 20 : ℕ) : ℝ) = 60 := by norm_num
          linarith))
      have h3 : (20 : ℝ) ^ 10 + 1 ≤ (20 : ℝ) ^ 20 := by norm_num
      exact h3.trans h20
    linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hsub : S ⊆ insert A ((Finset.Ioc A B).filter Nat.Prime) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
    by_cases hpa : p = A
    · exact Or.inl hpa
    · right
      have hle : A ≤ p := Nat.floor_le_of_le hp.2.2
      exact ⟨⟨by omega, hp.1.2⟩, hp.2.1⟩
  have hsum1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      (1 : ℝ) / (A : ℝ) + ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have h1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ insert A ((Finset.Ioc A B).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hnot : A ∉ (Finset.Ioc A B).filter Nat.Prime := by simp
    rw [Finset.sum_insert hnot] at h1
    exact h1
  have hle_lam :
      (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        ∑ m ∈ Finset.Ioc A B, ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) := by
    have heq : (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]; field_simp [hlp]
    rw [heq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime _) fun m hm _ => ?_
    have hm2 : 2 < m := by
      have h2A : (2 : ℝ) ≤ (A : ℝ) := by linarith [show (2 : ℝ) ≤ (20 : ℝ) ^ 10 by norm_num]
      have : 2 ≤ A := by exact_mod_cast h2A
      exact lt_of_le_of_lt this (Finset.mem_Ioc.mp hm).1
    have hpos : (0 : ℝ) < (m : ℝ) * Real.log (m : ℝ) :=
      mul_pos (by exact_mod_cast (by omega : 0 < m)) (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hpos.le
  have herr_le :
      (1 : ℝ) / (A : ℝ) +
        ((199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) +
          6 / (u * Real.exp u)) ≤ 1 / (SCALE : ℝ) := by
    have hv_nn : 0 ≤ (v + 6) * Real.exp (-(v / 2)) := mul_nonneg (by linarith) (Real.exp_pos _).le
    have hinvA : (1 : ℝ) / (A : ℝ) ≤ 1 / (20 : ℝ) ^ 10 := one_div_le_one_div_of_le (by positivity) hA_ge
    have h1 : (3 * u + 6) * Real.exp (-(u / 2)) = 3 * ((u + 2) * Real.exp (-u / 2)) := by
      rw [neg_div]; ring
    have h2 : (3 * u + 6) * Real.exp (-(u / 2)) ≤ 3 * (62 / (20 : ℝ) ^ 10) := by
      rw [h1]; exact mul_le_mul_of_nonneg_left (linear_exp_neg_half_le_of_ge_60 hu60) (by norm_num)
    have h3 : 6 / (u * Real.exp u) ≤ 6 / (60 * (20 : ℝ) ^ 10) := by
      have hexp : (20 : ℝ) ^ 10 ≤ Real.exp u :=
        (twenty_pow_le_exp_three_mul 10).trans (Real.exp_le_exp.mpr (by push_cast; linarith))
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul hu60 hexp (by positivity) (by linarith))
    have hnum : 1 / (20 : ℝ) ^ 10 + ((199 / 5000 : ℝ) * (3 * (62 / (20 : ℝ) ^ 10)) + 6 / (60 * (20 : ℝ) ^ 10)) ≤
        1 / (SCALE : ℝ) := by unfold SCALE; norm_num
    nlinarith
  linarith

/-- Discrete Abel summation identity for `∑_{n ∈ Ioc A M} Λ(n) * f(n)` against `ψ(n) - n` (`A < M`). -/
lemma abel_sum_vonMangoldt_eq {A M : ℕ} (hAM : A < M) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc A M, ArithmeticFunction.vonMangoldt n * f n) =
      (∑ n ∈ Finset.Ioc A M, f n) +
      (Chebyshev.psi (M : ℝ) - (M : ℝ)) * f M -
      (Chebyshev.psi (A : ℝ) - (A : ℝ)) * f (A + 1) +
      ∑ n ∈ Finset.Ico (A + 1) M, (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (f n - f (n + 1)) := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      ArithmeticFunction.vonMangoldt n = Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have h1 : Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.Icc 0 n, ArithmeticFunction.vonMangoldt k := by
      rw [Chebyshev.psi_eq_sum_Icc (n : ℝ), Nat.floor_natCast]
    have h2 : Chebyshev.psi ((n - 1 : ℕ) : ℝ) = ∑ k ∈ Finset.Icc 0 (n - 1), ArithmeticFunction.vonMangoldt k := by
      rw [Chebyshev.psi_eq_sum_Icc ((n - 1 : ℕ) : ℝ), Nat.floor_natCast]
    rw [h1, h2]
    have hsplit : Finset.Icc 0 n = insert n (Finset.Icc 0 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 0 (n - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show A + 1 ≤ M by omega)
  induction k with
  | zero =>
    simp only [add_zero]
    have hIoc : Finset.Ioc A (A + 1) = {A + 1} := by ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    have hIco : Finset.Ico (A + 1) (A + 1) = ∅ := Finset.Ico_eq_empty_of_le le_rfl
    rw [hIoc, hIco, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty]
    have hlam := hstep (A + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hlam
    rw [hlam]; push_cast; ring
  | succ k' ih =>
    have h1 : A + 1 + (k' + 1) = (A + 1 + k') + 1 := by omega
    rw [h1]
    have hIoc : Finset.Ioc A ((A + 1 + k') + 1) = insert ((A + 1 + k') + 1) (Finset.Ioc A (A + 1 + k')) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : (A + 1 + k') + 1 ∉ Finset.Ioc A (A + 1 + k') := by simp only [Finset.mem_Ioc]; omega
    have hIco : Finset.Ico (A + 1) ((A + 1 + k') + 1) =
        insert (A + 1 + k') (Finset.Ico (A + 1) (A + 1 + k')) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot2 : A + 1 + k' ∉ Finset.Ico (A + 1) (A + 1 + k') := by simp only [Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_insert hnot, Finset.sum_insert hnot, hIco, Finset.sum_insert hnot2, ih (by omega)]
    have hlam := hstep ((A + 1 + k') + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hlam
    rw [hlam]; push_cast; ring

/-- Monotonicity of `t ↦ t / Real.log t` on `[Real.exp 1, ∞)`. -/
private lemma div_log_mono_on_exp1 {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have h1x : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hderiv : ∀ t ∈ Set.Icc x y,
      HasDerivAt (fun s => s / Real.log s) ((Real.log t - 1) / (Real.log t) ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    have hlt1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr (hx.trans ht.1)
    have h : HasDerivAt (fun s => s / Real.log s) ((1 * Real.log t - t * t⁻¹) / (Real.log t) ^ 2) t :=
      (hasDerivAt_id t).div (Real.hasDerivAt_log ht0.ne') (by linarith)
    convert h using 1
    field_simp [ht0.ne', (show Real.log t ≠ 0 by linarith)]
  have hmono : MonotoneOn (fun s => s / Real.log s) (Set.Icc x y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x y)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have hlt1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (lt_of_lt_of_le hx0 ht'.1)).mpr (hx.trans ht'.1)
        exact div_nonneg (by linarith) (sq_nonneg _))
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- Derivative of `G_+(t) = t^2 * (1/(2 log t) + 1/(4 log^2 t) + 13/(40 log^3 t))` exceeds `t / log t` for `log t ≥ 7`. -/
private lemma hasDerivAt_pMomPlus (t : ℝ) (ht : Real.exp 7 ≤ t) :
    HasDerivAt (fun s => s ^ 2 * (1 / (2 * Real.log s) + 1 / (4 * (Real.log s) ^ 2) + 13 / (40 * (Real.log s) ^ 3)))
      (t / Real.log t + (3 / 20 : ℝ) * t / (Real.log t) ^ 3 - (39 / 40 : ℝ) * t / (Real.log t) ^ 4) t := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 7) ht
  have hl7 : 7 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht
  have hl_pos : 0 < Real.log t := by linarith
  have hL := Real.hasDerivAt_log ht0.ne'
  have h1 : HasDerivAt (fun s => (1 : ℝ) / (2 * Real.log s)) (-(2 * t⁻¹) / (2 * Real.log t) ^ 2) t := by
    have h : HasDerivAt (fun s => (1 : ℝ) / (2 * Real.log s))
        ((0 * (2 * Real.log t) - 1 * (2 * t⁻¹)) / (2 * Real.log t) ^ 2) t :=
      (hasDerivAt_const t (1 : ℝ)).div (hL.const_mul 2) (mul_ne_zero (by norm_num) hl_pos.ne')
    convert h using 1; ring
  have h2 : HasDerivAt (fun s => (1 : ℝ) / (4 * (Real.log s) ^ 2)) (-(4 * (2 * Real.log t * t⁻¹)) / (4 * (Real.log t) ^ 2) ^ 2) t := by
    have h : HasDerivAt (fun s => (1 : ℝ) / (4 * (Real.log s) ^ 2))
        ((0 * (4 * (Real.log t) ^ 2) - 1 * (4 * (2 * (Real.log t) ^ (2 - 1) * t⁻¹))) / (4 * (Real.log t) ^ 2) ^ 2) t :=
      (hasDerivAt_const t (1 : ℝ)).div ((hL.pow 2).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl_pos.ne'))
    convert h using 1; simp
  have h3 : HasDerivAt (fun s => (13 : ℝ) / (40 * (Real.log s) ^ 3)) (-(13 * (40 * (3 * (Real.log t) ^ 2 * t⁻¹))) / (40 * (Real.log t) ^ 3) ^ 2) t := by
    have h : HasDerivAt (fun s => (13 : ℝ) / (40 * (Real.log s) ^ 3))
        ((0 * (40 * (Real.log t) ^ 3) - 13 * (40 * (3 * (Real.log t) ^ (3 - 1) * t⁻¹))) / (40 * (Real.log t) ^ 3) ^ 2) t :=
      (hasDerivAt_const t (13 : ℝ)).div ((hL.pow 3).const_mul 40) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl_pos.ne'))
    convert h using 1; simp
  have hprod : HasDerivAt
      (fun s => s ^ 2 * (1 / (2 * Real.log s) + 1 / (4 * (Real.log s) ^ 2) + 13 / (40 * (Real.log s) ^ 3)))
      (↑(2 : ℕ) * t ^ (2 - 1) * (1 / (2 * Real.log t) + 1 / (4 * (Real.log t) ^ 2) + 13 / (40 * (Real.log t) ^ 3)) +
        t ^ 2 * (-(2 * t⁻¹) / (2 * Real.log t) ^ 2 + -(4 * (2 * Real.log t * t⁻¹)) / (4 * (Real.log t) ^ 2) ^ 2 +
          -(13 * (40 * (3 * (Real.log t) ^ 2 * t⁻¹))) / (40 * (Real.log t) ^ 3) ^ 2)) t :=
    (hasDerivAt_pow 2 t).mul ((h1.add h2).add h3)
  convert hprod using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [ht0.ne', hl_pos.ne']; ring

/-- Derivative of `G_-(t) = t^2 * (1/(2 log t) + 1/(4 log^2 t) + 1/(4 log^3 t))` is `< t / log t` for `t > 1`. -/
private lemma hasDerivAt_pMomMinus (t : ℝ) (ht : Real.exp 1 ≤ t) :
    HasDerivAt (fun s => s ^ 2 * (1 / (2 * Real.log s) + 1 / (4 * (Real.log s) ^ 2) + 1 / (4 * (Real.log s) ^ 3)))
      (t / Real.log t - (3 / 4 : ℝ) * t / (Real.log t) ^ 4) t := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hl1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht
  have hl_pos : 0 < Real.log t := by linarith
  have hL := Real.hasDerivAt_log ht0.ne'
  have h1 : HasDerivAt (fun s => (1 : ℝ) / (2 * Real.log s)) (-(2 * t⁻¹) / (2 * Real.log t) ^ 2) t := by
    have h : HasDerivAt (fun s => (1 : ℝ) / (2 * Real.log s))
        ((0 * (2 * Real.log t) - 1 * (2 * t⁻¹)) / (2 * Real.log t) ^ 2) t :=
      (hasDerivAt_const t (1 : ℝ)).div (hL.const_mul 2) (mul_ne_zero (by norm_num) hl_pos.ne')
    convert h using 1; ring
  have h2 : HasDerivAt (fun s => (1 : ℝ) / (4 * (Real.log s) ^ 2)) (-(4 * (2 * Real.log t * t⁻¹)) / (4 * (Real.log t) ^ 2) ^ 2) t := by
    have h : HasDerivAt (fun s => (1 : ℝ) / (4 * (Real.log s) ^ 2))
        ((0 * (4 * (Real.log t) ^ 2) - 1 * (4 * (2 * (Real.log t) ^ (2 - 1) * t⁻¹))) / (4 * (Real.log t) ^ 2) ^ 2) t :=
      (hasDerivAt_const t (1 : ℝ)).div ((hL.pow 2).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl_pos.ne'))
    convert h using 1; simp
  have h3 : HasDerivAt (fun s => (1 : ℝ) / (4 * (Real.log s) ^ 3)) (-(4 * (3 * (Real.log t) ^ 2 * t⁻¹)) / (4 * (Real.log t) ^ 3) ^ 2) t := by
    have h : HasDerivAt (fun s => (1 : ℝ) / (4 * (Real.log s) ^ 3))
        ((0 * (4 * (Real.log t) ^ 3) - 1 * (4 * (3 * (Real.log t) ^ (3 - 1) * t⁻¹))) / (4 * (Real.log t) ^ 3) ^ 2) t :=
      (hasDerivAt_const t (1 : ℝ)).div ((hL.pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl_pos.ne'))
    convert h using 1; simp
  have hprod : HasDerivAt
      (fun s => s ^ 2 * (1 / (2 * Real.log s) + 1 / (4 * (Real.log s) ^ 2) + 1 / (4 * (Real.log s) ^ 3)))
      (↑(2 : ℕ) * t ^ (2 - 1) * (1 / (2 * Real.log t) + 1 / (4 * (Real.log t) ^ 2) + 1 / (4 * (Real.log t) ^ 3)) +
        t ^ 2 * (-(2 * t⁻¹) / (2 * Real.log t) ^ 2 + -(4 * (2 * Real.log t * t⁻¹)) / (4 * (Real.log t) ^ 2) ^ 2 +
          -(4 * (3 * (Real.log t) ^ 2 * t⁻¹)) / (4 * (Real.log t) ^ 3) ^ 2)) t :=
    (hasDerivAt_pow 2 t).mul ((h1.add h2).add h3)
  convert hprod using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [ht0.ne', hl_pos.ne']; ring

/-- **Upper 2nd-Moment Prime Sum Bound (`pMomCeil10`)**:
    For `Real.exp 60 ≤ X` and `u : ℕ` with `60 ≤ u` and `(u : ℝ) ≤ Real.log X`,
    `∑_{p ≤ X, p prime} p ≤ X^2 * (pMomCeil10 u / SCALE)`. -/
theorem sum_primes_le_pMomCeil10
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {X : ℝ} {u : ℕ} (hu60 : 60 ≤ u) (hX : (u : ℝ) ≤ Real.log X) (hX_pos : 0 < X) :
    (∑ p ∈ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime, (p : ℝ)) ≤
      X ^ 2 * ((pMomCeil10 u : ℝ) / (SCALE : ℝ)) := by
  have hS := SCALE_real_pos
  have hlogX60 : (60 : ℝ) ≤ Real.log X := le_trans (by exact_mod_cast hu60) hX
  have hX_ge60 : Real.exp 60 ≤ X := (Real.le_log_iff_exp_le hX_pos).mp hlogX60
  set A := Nat.floor (Real.exp 20)
  set M := Nat.floor X
  have hA_le_e20 : (A : ℝ) ≤ Real.exp 20 := Nat.floor_le (Real.exp_pos 20).le
  have hA_gt_e19 : Real.exp 19 ≤ (A : ℝ) := by
    have h1 : Real.exp 19 + 1 ≤ Real.exp 20 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 : Real.exp 19 * 2 ≤ Real.exp 20 := by
        rw [show (20 : ℝ) = 19 + 1 by norm_num, Real.exp_add]
        exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos 19).le
      have h4 : (1 : ℝ) ≤ Real.exp 19 := Real.one_le_exp (by norm_num)
      linarith
    linarith [Nat.lt_floor_add_one (Real.exp 20)]
  have hAM : A ≤ M := Nat.floor_mono ((Real.exp_le_exp.mpr (by norm_num : (20 : ℝ) ≤ 60)).trans hX_ge60)
  have hM_le_X : (M : ℝ) ≤ X := Nat.floor_le hX_pos.le
  -- Split `Icc 2 M` at `A`: `≤ A` gives `≤ A^2 ≤ e^40`, `> A` uses Abel summation on `Λ(n) * (n / log n)`!
  have hsplit : (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (p : ℝ)) ≤
      Real.exp 40 + ∑ n ∈ Finset.Ioc A M, ArithmeticFunction.vonMangoldt n * ((n : ℝ) / Real.log (n : ℝ)) := by
    have hsub1 : (Finset.Icc 2 M).filter Nat.Prime ⊆
        Finset.Icc 1 A ∪ (Finset.Ioc A M).filter Nat.Prime := fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hp ⊢
      by_cases hpa : p ≤ A
      · exact Or.inl ⟨by omega, hpa⟩
      · exact Or.inr ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have h1 : (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (p : ℝ)) ≤
        ∑ p ∈ Finset.Icc 1 A ∪ (Finset.Ioc A M).filter Nat.Prime, (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Nat.cast_nonneg _
    have hdisj : Disjoint (Finset.Icc 1 A) ((Finset.Ioc A M).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1' h2'
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at h1' h2'; omega
    rw [Finset.sum_union hdisj] at h1
    have hhead : ∑ p ∈ Finset.Icc 1 A, (p : ℝ) ≤ Real.exp 40 := by
      calc ∑ p ∈ Finset.Icc 1 A, (p : ℝ) ≤ ∑ _p ∈ Finset.Icc 1 A, (A : ℝ) :=
            Finset.sum_le_sum fun p hp => by exact_mod_cast (Finset.mem_Icc.mp hp).2
        _ = (A : ℝ) * (A : ℝ) := by simp
        _ ≤ Real.exp 20 * Real.exp 20 := mul_le_mul hA_le_e20 hA_le_e20 (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp 40 := by rw [← Real.exp_add]; norm_num
    have htail : ∑ p ∈ (Finset.Ioc A M).filter Nat.Prime, (p : ℝ) ≤
        ∑ n ∈ Finset.Ioc A M, ArithmeticFunction.vonMangoldt n * ((n : ℝ) / Real.log (n : ℝ)) := by
      have heq : ∑ p ∈ (Finset.Ioc A M).filter Nat.Prime, (p : ℝ) =
          ∑ p ∈ (Finset.Ioc A M).filter Nat.Prime, ArithmeticFunction.vonMangoldt p * ((p : ℝ) / Real.log (p : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]; field_simp [hlp]
      rw [heq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime _) fun n hn _ => ?_
      have hn_ge : Real.exp 19 ≤ (n : ℝ) := hA_gt_e19.trans (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le)
      have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)])
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (div_nonneg (Nat.cast_nonneg _) hln)
    linarith
  have hltAM : A < M := by
    have : Real.exp 20 + 1 < X := by
      have h2 : Real.exp 20 * 2 < Real.exp 60 := by
        rw [show (60 : ℝ) = 20 + 40 by norm_num, Real.exp_add]
        exact mul_lt_mul_of_pos_left (by linarith [Real.add_one_le_exp (40 : ℝ)]) (Real.exp_pos 20)
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 20)]
    have hlt' : (A : ℝ) < (M : ℝ) := by linarith [Nat.lt_floor_add_one X]
    exact_mod_cast hlt'
  -- Apply Abel summation with `f n = n / log n`!
  let f : ℕ → ℝ := fun n => (n : ℝ) / Real.log (n : ℝ)
  have habel := abel_sum_vonMangoldt_eq hltAM f
  have hPsi := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  have hR_bd : ∀ n : ℕ, A ≤ n → n ≤ M →
      |Chebyshev.psi (n : ℝ) - (n : ℝ)| ≤ (199 / 5000 : ℝ) * Real.sqrt X * (Real.log X) ^ 2 := by
    intro n hnA hnM
    have hn_e19 : Real.exp 19 ≤ (n : ℝ) := hA_gt_e19.trans (by exact_mod_cast hnA)
    have hn_le_X : (n : ℝ) ≤ X := (Nat.cast_le.mpr hnM).trans hM_le_X
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)])
    have hln_le : Real.log (n : ℝ) ≤ Real.log X := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 19) hn_e19) hn_le_X
    refine (hPsi (n : ℝ) hn_e19).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hn_le_X)
      (pow_le_pow_left₀ hln_nn hln_le 2) (sq_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hf_mono : ∀ n : ℕ, A ≤ n → f n ≤ f (n + 1) := fun n hn => by
    dsimp [f]
    exact div_log_mono_on_exp1 ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 19)).trans (hA_gt_e19.trans (by exact_mod_cast hn)))
      (by push_cast; linarith)
  have hfM_le : f M ≤ X / Real.log X := by
    dsimp [f]
    exact div_log_mono_on_exp1 ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 19)).trans (hA_gt_e19.trans (by exact_mod_cast hAM))) hM_le_X
  have hfA1_nn : 0 ≤ f (A + 1) := by
    dsimp [f]
    have h1 : Real.exp 19 ≤ ((A + 1 : ℕ) : ℝ) := hA_gt_e19.trans (by push_cast; linarith)
    exact div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)]))
  have hfM_ge_A1 : A < M → f (A + 1) ≤ f M := fun hlt => by
    dsimp [f]
    exact div_log_mono_on_exp1 ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 19)).trans (hA_gt_e19.trans (by push_cast; linarith)))
      (by exact_mod_cast hlt)
  -- Bound the Abel remainder `≤ (4/25) * X^(3/2) * log X`!
  set B_R := (199 / 5000 : ℝ) * Real.sqrt X * (Real.log X) ^ 2
  have hBR_nn : 0 ≤ B_R := by positivity
  have hrem_le :
      (Chebyshev.psi (M : ℝ) - (M : ℝ)) * f M -
      (Chebyshev.psi (A : ℝ) - (A : ℝ)) * f (A + 1) +
      ∑ n ∈ Finset.Ico (A + 1) M, (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (f n - f (n + 1)) ≤
        2 * B_R * (X / Real.log X) := by
    by_cases hlt : A < M
    · have h1 : (Chebyshev.psi (M : ℝ) - (M : ℝ)) * f M ≤ B_R * f M :=
        mul_le_mul_of_nonneg_right ((abs_le.mp (hR_bd M hAM le_rfl)).2) (hfA1_nn.trans (hfM_ge_A1 hlt))
      have h2 : -(Chebyshev.psi (A : ℝ) - (A : ℝ)) * f (A + 1) ≤ B_R * f (A + 1) := by
        have := (abs_le.mp (hR_bd A le_rfl hAM)).1
        nlinarith [hfA1_nn]
      have h3 : ∑ n ∈ Finset.Ico (A + 1) M, (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (f n - f (n + 1)) ≤
          B_R * (f M - f (A + 1)) := by
        have hpt : ∀ n ∈ Finset.Ico (A + 1) M,
            (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (f n - f (n + 1)) ≤ B_R * (f (n + 1) - f n) := fun n hn => by
          have hn' := Finset.mem_Ico.mp hn
          have hdiff : 0 ≤ f (n + 1) - f n := sub_nonneg.mpr (hf_mono n (by omega))
          have hlo := (abs_le.mp (hR_bd n (by omega) (by omega))).1
          nlinarith
        have htel : ∑ n ∈ Finset.Ico (A + 1) M, (f (n + 1) - f n) = f M - f (A + 1) := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show A + 1 ≤ M by omega)
          rw [hd]
          clear h1 h2 hpt hd
          induction d with
          | zero => simp
          | succ d' ihd =>
            rw [show A + 1 + (d' + 1) = (A + 1 + d') + 1 by omega, Finset.sum_Ico_succ_top (by omega), ihd]; ring
        calc ∑ n ∈ Finset.Ico (A + 1) M, (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (f n - f (n + 1))
            ≤ ∑ n ∈ Finset.Ico (A + 1) M, B_R * (f (n + 1) - f n) := Finset.sum_le_sum hpt
          _ = B_R * ∑ n ∈ Finset.Ico (A + 1) M, (f (n + 1) - f n) := by rw [← Finset.mul_sum]
          _ = B_R * (f M - f (A + 1)) := by rw [htel]
      have htot : B_R * f M + B_R * f (A + 1) + B_R * (f M - f (A + 1)) = 2 * B_R * f M := by ring
      calc _ ≤ B_R * f M + B_R * f (A + 1) + B_R * (f M - f (A + 1)) := by linarith
        _ = 2 * B_R * f M := htot
        _ ≤ 2 * B_R * (X / Real.log X) := mul_le_mul_of_nonneg_left hfM_le (by positivity)
    · exact False.elim (hlt hltAM)
  -- Bound the main discrete sum `∑_{n ∈ Ioc A M} f n ≤ G_+(X) + X`!
  let Gp : ℝ → ℝ := fun s => s ^ 2 * (1 / (2 * Real.log s) + 1 / (4 * (Real.log s) ^ 2) + 13 / (40 * (Real.log s) ^ 3))
  have hmain_le : ∑ n ∈ Finset.Ioc A M, f n ≤ Gp X + X := by
    have hstep_gp : ∀ n : ℕ, A < n → f n ≤ Gp ((n + 1 : ℕ) : ℝ) - Gp (n : ℝ) := fun n hn => by
      have hn_e7 : Real.exp 7 ≤ (n : ℝ) :=
        ((Real.exp_le_exp.mpr (by norm_num : (7 : ℝ) ≤ 19)).trans hA_gt_e19).trans (by exact_mod_cast hn.le)
      have hmv := exists_hasDerivAt_eq_slope Gp
        (fun t => t / Real.log t + (3 / 20 : ℝ) * t / (Real.log t) ^ 3 - (39 / 40 : ℝ) * t / (Real.log t) ^ 4)
        (by push_cast; linarith : (n : ℝ) < ((n + 1 : ℕ) : ℝ))
        (fun t ht => (hasDerivAt_pMomPlus t (hn_e7.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hasDerivAt_pMomPlus t (hn_e7.trans ht.1.le))
      rcases hmv with ⟨c, ⟨hnc, _⟩, hslope⟩
      have hden : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hden, div_one] at hslope
      have hc_e7 : Real.exp 7 ≤ c := hn_e7.trans hnc.le
      have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 7) hc_e7
      have hlc7 : 7 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hc_e7
      have hcorr : 0 ≤ (3 / 20 : ℝ) * c / (Real.log c) ^ 3 - (39 / 40 : ℝ) * c / (Real.log c) ^ 4 := by
        have hlc0 : (0 : ℝ) < Real.log c := by linarith
        have heq : (3 / 20 : ℝ) * c / (Real.log c) ^ 3 - (39 / 40 : ℝ) * c / (Real.log c) ^ 4 =
            c * (6 * Real.log c - 39) / (40 * (Real.log c) ^ 4) := by field_simp [hlc0.ne']; ring
        rw [heq]; exact div_nonneg (mul_nonneg hc0.le (by linarith)) (by positivity)
      have hfm : f n ≤ c / Real.log c :=
        div_log_mono_on_exp1 ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 7)).trans hn_e7) hnc.le
      linarith
    have hIoc_split : Finset.Ioc A M = insert M (Finset.Ioc A (M - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotM : M ∉ Finset.Ioc A (M - 1) := by simp only [Finset.mem_Ioc]; omega
    rw [hIoc_split, Finset.sum_insert hnotM]
    have htel : ∑ n ∈ Finset.Ioc A (M - 1), (Gp ((n + 1 : ℕ) : ℝ) - Gp (n : ℝ)) = Gp (M : ℝ) - Gp ((A + 1 : ℕ) : ℝ) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show A ≤ M - 1 by omega)
      have hMeq : M = A + 1 + d := by omega
      rw [hd, hMeq]
      clear hd hMeq hIoc_split hnotM hstep_gp
      induction d with
      | zero => simp
      | succ d' ihd =>
        have hI : Finset.Ioc A (A + (d' + 1)) = insert (A + (d' + 1)) (Finset.Ioc A (A + d')) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hn : A + (d' + 1) ∉ Finset.Ioc A (A + d') := by simp only [Finset.mem_Ioc]; omega
        rw [hI, Finset.sum_insert hn, ihd]
        have heq1 : A + (d' + 1) = A + 1 + d' := by omega
        have heq2 : A + (d' + 1) + 1 = A + 1 + (d' + 1) := by omega
        rw [heq2, heq1]; ring
    have hGp_mono : Gp (M : ℝ) ≤ Gp X := by
      have hM_e7 : Real.exp 7 ≤ (M : ℝ) :=
        ((Real.exp_le_exp.mpr (by norm_num : (7 : ℝ) ≤ 19)).trans hA_gt_e19).trans (by exact_mod_cast hAM)
      have hmono : MonotoneOn Gp (Set.Icc (M : ℝ) X) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t ht => (hasDerivAt_pMomPlus t (hM_e7.trans ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => (hasDerivAt_pMomPlus t (hM_e7.trans (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' := interior_subset ht
            rw [(hasDerivAt_pMomPlus t (hM_e7.trans ht'.1)).deriv]
            have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 7) (hM_e7.trans ht'.1)
            have hl7 : 7 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr (hM_e7.trans ht'.1)
            have hlc0 : (0 : ℝ) < Real.log t := by linarith
            have hcorr : 0 ≤ (3 / 20 : ℝ) * t / (Real.log t) ^ 3 - (39 / 40 : ℝ) * t / (Real.log t) ^ 4 := by
              have heq : (3 / 20 : ℝ) * t / (Real.log t) ^ 3 - (39 / 40 : ℝ) * t / (Real.log t) ^ 4 =
                  t * (6 * Real.log t - 39) / (40 * (Real.log t) ^ 4) := by field_simp [hlc0.ne']; ring
              rw [heq]; exact div_nonneg (mul_nonneg ht0.le (by linarith)) (by positivity)
            linarith [div_nonneg ht0.le hlc0.le])
      exact hmono ⟨le_rfl, hM_le_X⟩ ⟨hM_le_X, le_rfl⟩ hM_le_X
    have hGpA_nn : 0 ≤ Gp ((A + 1 : ℕ) : ℝ) := by
      dsimp [Gp]
      have h1 : Real.exp 19 ≤ ((A + 1 : ℕ) : ℝ) := hA_gt_e19.trans (by push_cast; linarith)
      have h2 : 0 ≤ Real.log ((A + 1 : ℕ) : ℝ) := Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)])
      positivity
    have hfM_le_X : f M ≤ X := hfM_le.trans (div_le_self hX_pos.le (by linarith))
    have hsum_le := (Finset.sum_le_sum fun n hn => hstep_gp n (Finset.mem_Ioc.mp hn).1).trans htel.le
    linarith
  -- Combine: `Gp X / X^2 ≤ (20 u^2 + 10 u + 13)/(40 u^3)` and all errors `/ X^2 ≤ 1 / SCALE`!
  have hGp_le_u : Gp X ≤ X ^ 2 * ((20 * (u : ℝ) ^ 2 + 10 * (u : ℝ) + 13) / (40 * (u : ℝ) ^ 3)) := by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
    have h1 : 1 / (2 * Real.log X) ≤ 1 / (2 * (u : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (4 * (Real.log X) ^ 2) ≤ 1 / (4 * (u : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hX 2) (by norm_num))
    have h3 : 13 / (40 * (Real.log X) ^ 3) ≤ 13 / (40 * (u : ℝ) ^ 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hX 3) (by norm_num))
    have hrew : 1 / (2 * (u : ℝ)) + 1 / (4 * (u : ℝ) ^ 2) + 13 / (40 * (u : ℝ) ^ 3) =
        (20 * (u : ℝ) ^ 2 + 10 * (u : ℝ) + 13) / (40 * (u : ℝ) ^ 3) := by field_simp [hu_pos.ne']; ring
    dsimp [Gp]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg X)
  have herr_tot : Real.exp 40 + X + 2 * B_R * (X / Real.log X) ≤ X ^ 2 * (1 / (SCALE : ℝ)) := by
    have hX2_pos : 0 < X ^ 2 := sq_pos_of_pos hX_pos
    have h1 : Real.exp 40 / X ^ 2 ≤ 1 / (20 : ℝ) ^ 10 := by
      have hX2_ge : Real.exp 120 ≤ X ^ 2 := by
        calc Real.exp 120 = Real.exp 60 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ X ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hX_ge60 2
      have hdiv : Real.exp 40 / X ^ 2 ≤ Real.exp (-80) := by
        rw [div_le_iff₀ hX2_pos]
        calc Real.exp 40 = Real.exp (-80) * Real.exp 120 := by rw [← Real.exp_add]; norm_num
          _ ≤ Real.exp (-80) * X ^ 2 := mul_le_mul_of_nonneg_left hX2_ge (Real.exp_pos _).le
      exact hdiv.trans (exp_neg_le_of_ge_30 (by norm_num))
    have h2 : X / X ^ 2 ≤ 1 / (20 : ℝ) ^ 10 := by
      rw [sq, div_mul_cancel_left₀ hX_pos.ne']
      exact (inv_anti₀ (Real.exp_pos 60) hX_ge60).trans (by rw [← Real.exp_neg]; exact exp_neg_le_of_ge_30 (by norm_num : (30 : ℝ) ≤ 60))
    have h3 : (2 * B_R * (X / Real.log X)) / X ^ 2 ≤ (199 / 2500 : ℝ) * (62 / (20 : ℝ) ^ 10) := by
      have hrew : (2 * B_R * (X / Real.log X)) / X ^ 2 =
          (199 / 2500 : ℝ) * (Real.log X * Real.exp (-Real.log X / 2)) := by
        have hsq : Real.exp (-Real.log X / 2) = (Real.sqrt X)⁻¹ := by
          rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log hX_pos]
        rw [hsq]; dsimp [B_R]
        have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
        have hlog0 : Real.log X ≠ 0 := by linarith
        field_simp [hX_pos.ne', hsq_pos.ne', hlog0]
        rw [Real.sq_sqrt hX_pos.le]; ring
      rw [hrew]
      have hle : Real.log X * Real.exp (-Real.log X / 2) ≤ (Real.log X + 2) * Real.exp (-Real.log X / 2) := by
        nlinarith [Real.exp_pos (-Real.log X / 2)]
      exact mul_le_mul_of_nonneg_left (hle.trans (linear_exp_neg_half_le_of_ge_60 hlogX60)) (by norm_num)
    have hnum : 1 / (20 : ℝ) ^ 10 + 1 / (20 : ℝ) ^ 10 + (199 / 2500 : ℝ) * (62 / (20 : ℝ) ^ 10) ≤ 1 / (SCALE : ℝ) := by
      unfold SCALE; norm_num
    rw [← div_le_iff₀' hX2_pos]
    have hdiv_add : (Real.exp 40 + X + 2 * B_R * (X / Real.log X)) / X ^ 2 =
        Real.exp 40 / X ^ 2 + X / X ^ 2 + (2 * B_R * (X / Real.log X)) / X ^ 2 := by ring
    linarith
  have hpMom_ge : (20 * (u : ℝ) ^ 2 + 10 * (u : ℝ) + 13) / (40 * (u : ℝ) ^ 3) + 1 / (SCALE : ℝ) ≤
      (pMomCeil10 u : ℝ) / (SCALE : ℝ) := by
    unfold pMomCeil10; dsimp only
    have hden_pos : (0 : ℤ) < 40 * (u : ℤ) * (u : ℤ) * (u : ℤ) := by positivity
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real ((20 * (u : ℤ) * (u : ℤ) + 10 * (u : ℤ) + 13) * SCALE) hden_pos) hS.le
    have hrew : (((20 * (u : ℤ) * (u : ℤ) + 10 * (u : ℤ) + 13) * SCALE : ℤ) : ℝ) /
        ((40 * (u : ℤ) * (u : ℤ) * (u : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) =
        (20 * (u : ℝ) ^ 2 + 10 * (u : ℝ) + 13) / (40 * (u : ℝ) ^ 3) := by
      push_cast; field_simp [hS.ne', (show (u : ℝ) ≠ 0 by exact_mod_cast (by omega : u ≠ 0))]
    have hcast : ((ceilDiv ((20 * (u : ℤ) * (u : ℤ) + 10 * (u : ℤ) + 13) * SCALE)
          (40 * (u : ℤ) * (u : ℤ) * (u : ℤ)) + 1 : ℤ) : ℝ) / (SCALE : ℝ) =
        (ceilDiv ((20 * (u : ℤ) * (u : ℤ) + 10 * (u : ℤ) + 13) * SCALE)
          (40 * (u : ℤ) * (u : ℤ) * (u : ℤ)) : ℝ) / (SCALE : ℝ) + 1 / (SCALE : ℝ) := by push_cast; ring
    rw [hcast]; linarith
  have hcomb : ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (p : ℝ) ≤
      X ^ 2 * ((20 * (u : ℝ) ^ 2 + 10 * (u : ℝ) + 13) / (40 * (u : ℝ) ^ 3) + 1 / (SCALE : ℝ)) := by
    linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_left hpMom_ge (sq_nonneg X))

/-- **Lower 2nd-Moment Prime Sum Bound (`pMomFloor10`)**:
    For `60 ≤ r` and `X = Real.exp r`,
    `X^2 * (pMomFloor10 r / SCALE) ≤ ∑_{p ≤ X, p prime} p`. -/
theorem pMomFloor10_le_sum_primes
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {r : ℕ} (hr60 : 60 ≤ r) :
    let X := Real.exp (r : ℝ)
    X ^ 2 * ((pMomFloor10 r : ℝ) / (SCALE : ℝ)) ≤
      ∑ p ∈ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime, (p : ℝ) := by
  intro X
  have hS := SCALE_real_pos
  have hX_pos : 0 < X := Real.exp_pos _
  by_cases hp0 : pMomFloor10 r ≤ 0
  · have hlhs : X ^ 2 * ((pMomFloor10 r : ℝ) / (SCALE : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg X) (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hp0) hS.le)
    exact hlhs.trans (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  push Not at hp0
  have hlogX : Real.log X = (r : ℝ) := Real.log_exp _
  have hr60R : (60 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr60
  have hX_ge60 : Real.exp 60 ≤ X := Real.exp_le_exp.mpr hr60R
  set A := Nat.floor (Real.exp 20)
  set M := Nat.floor X
  have hA_le_e20 : (A : ℝ) ≤ Real.exp 20 := Nat.floor_le (Real.exp_pos 20).le
  have hA_gt_e19 : Real.exp 19 ≤ (A : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp 19 * 2 ≤ Real.exp 20 := by
      rw [show (20 : ℝ) = 19 + 1 by norm_num, Real.exp_add]
      exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos 19).le
    linarith [Nat.lt_floor_add_one (Real.exp 20), Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)]
  have hAM : A ≤ M := Nat.floor_mono ((Real.exp_le_exp.mpr (by norm_num : (20 : ℝ) ≤ 60)).trans hX_ge60)
  have hM_le_X : (M : ℝ) ≤ X := Nat.floor_le hX_pos.le
  -- Relate `∑_{p ∈ Ioc A M} p` to `∑_{n ∈ Ioc A M} Λ(n) * (n / log n)` minus non-prime powers `p^k` (`k ≥ 2`)!
  let f : ℕ → ℝ := fun n => (n : ℝ) / Real.log (n : ℝ)
  have hsub_pp :
      (∑ n ∈ Finset.Ioc A M, ArithmeticFunction.vonMangoldt n * f n) -
        (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (p : ℝ)) ≤
      (2 * (r : ℝ)) * (X * Real.sqrt X) := by
    have hsub : (Finset.Ioc A M).filter Nat.Prime ⊆ (Finset.Icc 2 M).filter Nat.Prime := fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.two_le, hp.1.2⟩, hp.2⟩
    have hge1 : ∑ p ∈ (Finset.Ioc A M).filter Nat.Prime, (p : ℝ) ≤ ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    have hsplit : ∑ n ∈ Finset.Ioc A M, ArithmeticFunction.vonMangoldt n * f n =
        (∑ n ∈ (Finset.Ioc A M).filter Nat.Prime, ArithmeticFunction.vonMangoldt n * f n) +
        (∑ n ∈ (Finset.Ioc A M).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n * f n) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpr_eq : ∑ n ∈ (Finset.Ioc A M).filter Nat.Prime, ArithmeticFunction.vonMangoldt n * f n =
        ∑ p ∈ (Finset.Ioc A M).filter Nat.Prime, (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      dsimp [f]; rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]; field_simp [hlp]
    -- Every non-prime `n ∈ Ioc A M` with `Λ n ≠ 0` is a prime power `p^k` with `k ≥ 2`, `p ≤ √X`, `k ≤ 2*r`!
    -- Even simpler: `Λ n / log n ≤ 1`, so each such `n` contributes `≤ n ≤ X`, and there are `≤ 2 * r * √X` such `n`!
    have hnp_le :
        (∑ n ∈ (Finset.Ioc A M).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n * f n) ≤
          (2 * (r : ℝ)) * (X * Real.sqrt X) := by
      -- Map `(p, k) ∈ Icc 2 ⌊√X⌋ × Icc 2 (2 * r) ↦ p ^ k` covers every non-prime prime-power `n ≤ M`!
      set K_top := 2 * r
      set P_top := Nat.floor (Real.sqrt X)
      set Img := (Finset.Icc 2 P_top ×ˢ Finset.Icc 2 K_top).image (fun pk => pk.1 ^ pk.2)
      have hterm_le : ∀ n ∈ (Finset.Ioc A M).filter (fun n => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n * f n ≤ if n ∈ Img then X else 0 := fun n hn => by
        have hnM : n ≤ M := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
        have hnp : ¬ n.Prime := (Finset.mem_filter.mp hn).2
        have hn_pos : 0 < n := by
          have : (2 : ℝ) ≤ (A : ℝ) := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19), show (2 : ℝ) ≤ Real.exp 19 by linarith [Real.add_one_le_exp (19 : ℝ)]]
          have hA2 : 2 ≤ A := by exact_mod_cast this
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
        by_cases hpp : IsPrimePow n
        · rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk0, rfl⟩
          have hk2 : 2 ≤ k := by
            by_contra hlt; have hk1 : k = 1 := by omega
            subst hk1; simp at hnp; exact hnp hp
          have hp_le : p ≤ P_top := by
            refine Nat.le_floor ?_
            have hp2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
            have hp2X : (p : ℝ) ^ 2 ≤ X := (by exact_mod_cast (hp2.trans hnM) : (p : ℝ) ^ 2 ≤ (M : ℝ)).trans hM_le_X
            calc (p : ℝ) = Real.sqrt ((p : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg p)).symm
              _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hp2X
          have hk_le : k ≤ K_top := by
            have h2k : (2 : ℝ) ^ k ≤ X :=
              (by exact_mod_cast (Nat.pow_le_pow_left hp.two_le k |>.trans hnM) : (2 : ℝ) ^ k ≤ (M : ℝ)).trans hM_le_X
            have hlog2k : (k : ℝ) * Real.log 2 ≤ (r : ℝ) := by
              have := Real.log_le_log (by positivity) h2k
              rwa [Real.log_pow, hlogX] at this
            have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
            have : (k : ℝ) ≤ (2 * r : ℕ) := by push_cast; nlinarith
            exact_mod_cast this
          have hmem : p ^ k ∈ Img :=
            Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
          simp only [hmem, ↓reduceIte]
          have hlam_le : ArithmeticFunction.vonMangoldt (p ^ k) ≤ Real.log ((p ^ k : ℕ) : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
          have hlog_pos : 0 < Real.log ((p ^ k : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < p ^ k from one_lt_pow₀ hp.one_lt (by omega)))
          dsimp [f]
          have hle1 : ArithmeticFunction.vonMangoldt (p ^ k) / Real.log ((p ^ k : ℕ) : ℝ) ≤ 1 :=
            (div_le_one hlog_pos).mpr hlam_le
          have hpk_le : ((p ^ k : ℕ) : ℝ) ≤ X := (Nat.cast_le.mpr hnM).trans hM_le_X
          calc ArithmeticFunction.vonMangoldt (p ^ k) * (((p ^ k : ℕ) : ℝ) / Real.log ((p ^ k : ℕ) : ℝ))
              = (ArithmeticFunction.vonMangoldt (p ^ k) / Real.log ((p ^ k : ℕ) : ℝ)) * ((p ^ k : ℕ) : ℝ) := by ring
            _ ≤ 1 * ((p ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
            _ ≤ X := by linarith
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
          split_ifs <;> linarith
      have hcard_Img : (Img.card : ℝ) ≤ (2 * (r : ℝ)) * Real.sqrt X := by
        have hc1 : Img.card ≤ (Finset.Icc 2 P_top).card * (Finset.Icc 2 K_top).card := by
          calc Img.card ≤ (Finset.Icc 2 P_top ×ˢ Finset.Icc 2 K_top).card := Finset.card_image_le
            _ = (Finset.Icc 2 P_top).card * (Finset.Icc 2 K_top).card := Finset.card_product _ _
        have hc2 : (Finset.Icc 2 P_top).card ≤ P_top := by simp
        have hc3 : (Finset.Icc 2 K_top).card ≤ K_top := by simp
        have hc4 : (Img.card : ℝ) ≤ (P_top : ℝ) * (K_top : ℝ) := by
          exact_mod_cast (hc1.trans (Nat.mul_le_mul hc2 hc3))
        have hP_le : (P_top : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
        calc (Img.card : ℝ) ≤ (P_top : ℝ) * (K_top : ℝ) := hc4
          _ ≤ Real.sqrt X * (2 * (r : ℝ)) := by
              have : (K_top : ℝ) = 2 * (r : ℝ) := by dsimp [K_top]; push_cast; ring
              rw [this]; exact mul_le_mul_of_nonneg_right hP_le (by positivity)
          _ = (2 * (r : ℝ)) * Real.sqrt X := by ring
      calc ∑ n ∈ (Finset.Ioc A M).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n * f n
          ≤ ∑ n ∈ (Finset.Ioc A M).filter (fun n => ¬ n.Prime), (if n ∈ Img then X else 0) := Finset.sum_le_sum hterm_le
        _ = ∑ n ∈ ((Finset.Ioc A M).filter (fun n => ¬ n.Prime)).filter (· ∈ Img), X := by rw [← Finset.sum_filter]
        _ ≤ ∑ _n ∈ Img, X := Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ _ _ => hX_pos.le)
        _ = (Img.card : ℝ) * X := by simp
        _ ≤ ((2 * (r : ℝ)) * Real.sqrt X) * X := mul_le_mul_of_nonneg_right hcard_Img hX_pos.le
        _ = (2 * (r : ℝ)) * (X * Real.sqrt X) := by ring
    linarith
  -- Apply Abel summation and lower-bound `∑_{n ∈ Ioc A M} f n ≥ G_-(M) - G_-(A)`!
  have hltAM : A < M := by
    have : Real.exp 20 + 1 < X := by
      have h2 : Real.exp 20 * 2 < Real.exp 60 := by
        rw [show (60 : ℝ) = 20 + 40 by norm_num, Real.exp_add]
        exact mul_lt_mul_of_pos_left (by linarith [Real.add_one_le_exp (40 : ℝ)]) (Real.exp_pos 20)
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 20)]
    exact_mod_cast (show (A : ℝ) < (M : ℝ) by linarith [Nat.lt_floor_add_one X])
  have habel := abel_sum_vonMangoldt_eq hltAM f
  have hPsi := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  set B_R := (199 / 5000 : ℝ) * Real.sqrt X * (r : ℝ) ^ 2
  have hR_bd : ∀ n : ℕ, A ≤ n → n ≤ M → |Chebyshev.psi (n : ℝ) - (n : ℝ)| ≤ B_R := by
    intro n hnA hnM
    have hn_e19 : Real.exp 19 ≤ (n : ℝ) := hA_gt_e19.trans (by exact_mod_cast hnA)
    have hn_le_X : (n : ℝ) ≤ X := (Nat.cast_le.mpr hnM).trans hM_le_X
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)])
    have hln_le : Real.log (n : ℝ) ≤ (r : ℝ) := hlogX ▸ Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 19) hn_e19) hn_le_X
    refine (hPsi (n : ℝ) hn_e19).trans ?_
    dsimp [B_R]; rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hn_le_X)
      (pow_le_pow_left₀ hln_nn hln_le 2) (sq_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hf_mono : ∀ n : ℕ, A ≤ n → f n ≤ f (n + 1) := fun n hn => by
    dsimp [f]
    exact div_log_mono_on_exp1 ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 19)).trans (hA_gt_e19.trans (by exact_mod_cast hn)))
      (by push_cast; linarith)
  have hfM_le : f M ≤ X / (r : ℝ) := by
    dsimp [f]; rw [← hlogX]
    exact div_log_mono_on_exp1 ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 19)).trans (hA_gt_e19.trans (by exact_mod_cast hAM))) hM_le_X
  have hfA1_nn : 0 ≤ f (A + 1) := by
    dsimp [f]
    have h1 : Real.exp 19 ≤ ((A + 1 : ℕ) : ℝ) := hA_gt_e19.trans (by push_cast; linarith)
    exact div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)]))
  have hfM_ge_A1 : f (A + 1) ≤ f M := by
    dsimp [f]
    exact div_log_mono_on_exp1 ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 19)).trans (hA_gt_e19.trans (by push_cast; linarith)))
      (by exact_mod_cast hltAM)
  have hrem_ge :
      -(2 * B_R * (X / (r : ℝ))) ≤
      (Chebyshev.psi (M : ℝ) - (M : ℝ)) * f M -
      (Chebyshev.psi (A : ℝ) - (A : ℝ)) * f (A + 1) +
      ∑ n ∈ Finset.Ico (A + 1) M, (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (f n - f (n + 1)) := by
    have h1 : -(B_R * f M) ≤ (Chebyshev.psi (M : ℝ) - (M : ℝ)) * f M := by
      have := (abs_le.mp (hR_bd M hAM le_rfl)).1
      nlinarith [hfA1_nn.trans hfM_ge_A1]
    have h2 : -(B_R * f (A + 1)) ≤ -(Chebyshev.psi (A : ℝ) - (A : ℝ)) * f (A + 1) := by
      have := (abs_le.mp (hR_bd A le_rfl hAM)).2
      nlinarith [hfA1_nn]
    have h3 : -(B_R * (f M - f (A + 1))) ≤
        ∑ n ∈ Finset.Ico (A + 1) M, (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (f n - f (n + 1)) := by
      have hpt : ∀ n ∈ Finset.Ico (A + 1) M,
          -(B_R * (f (n + 1) - f n)) ≤ (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (f n - f (n + 1)) := fun n hn => by
        have hn' := Finset.mem_Ico.mp hn
        have hdiff : 0 ≤ f (n + 1) - f n := sub_nonneg.mpr (hf_mono n (by omega))
        have hhi := (abs_le.mp (hR_bd n (by omega) (by omega))).2
        nlinarith
      have htel : ∑ n ∈ Finset.Ico (A + 1) M, (f (n + 1) - f n) = f M - f (A + 1) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show A + 1 ≤ M by omega)
        rw [hd]; clear h1 h2 hpt hd
        induction d with
        | zero => simp
        | succ d' ihd =>
          rw [show A + 1 + (d' + 1) = (A + 1 + d') + 1 by omega, Finset.sum_Ico_succ_top (by omega), ihd]; ring
      calc -(B_R * (f M - f (A + 1)))
          = ∑ n ∈ Finset.Ico (A + 1) M, -(B_R * (f (n + 1) - f n)) := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum, htel]
        _ ≤ _ := Finset.sum_le_sum hpt
    have hBR_nn : 0 ≤ B_R := by positivity
    have h4 : 2 * B_R * f M ≤ 2 * B_R * (X / (r : ℝ)) := mul_le_mul_of_nonneg_left hfM_le (by positivity)
    linarith
  let Gm : ℝ → ℝ := fun s => s ^ 2 * (1 / (2 * Real.log s) + 1 / (4 * (Real.log s) ^ 2) + 1 / (4 * (Real.log s) ^ 3))
  have hmain_ge : Gm X - Real.exp 40 - X ≤ ∑ n ∈ Finset.Ioc A M, f n := by
    have hstep_gm : ∀ n : ℕ, A ≤ n → Gm ((n + 1 : ℕ) : ℝ) - Gm (n : ℝ) ≤ f (n + 1) := fun n hn => by
      have hn_e1 : Real.exp 1 ≤ (n : ℝ) :=
        ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 19)).trans hA_gt_e19).trans (by exact_mod_cast hn)
      have hmv := exists_hasDerivAt_eq_slope Gm
        (fun t => t / Real.log t - (3 / 4 : ℝ) * t / (Real.log t) ^ 4)
        (by push_cast; linarith : (n : ℝ) < ((n + 1 : ℕ) : ℝ))
        (fun t ht => (hasDerivAt_pMomMinus t (hn_e1.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hasDerivAt_pMomMinus t (hn_e1.trans ht.1.le))
      rcases hmv with ⟨c, ⟨hnc, hcn1⟩, hslope⟩
      have hden : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hden, div_one] at hslope
      have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) (hn_e1.trans hnc.le)
      have hfm : c / Real.log c ≤ f (n + 1) := div_log_mono_on_exp1 (hn_e1.trans hnc.le) hcn1.le
      have hsub_nn : 0 ≤ (3 / 4 : ℝ) * c / (Real.log c) ^ 4 := by positivity
      linarith
    have htel : ∑ n ∈ Finset.Ico A M, (Gm ((n + 1 : ℕ) : ℝ) - Gm (n : ℝ)) = Gm (M : ℝ) - Gm (A : ℝ) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hAM
      rw [hd]; clear hd hstep_gm
      induction d with
      | zero => simp
      | succ d' ihd =>
        rw [show A + (d' + 1) = (A + d') + 1 by omega, Finset.sum_Ico_succ_top (by omega), ihd]; ring
    have hshift : ∑ n ∈ Finset.Ico A M, f (n + 1) = ∑ n ∈ Finset.Ioc A M, f n := by
      refine Finset.sum_nbij (fun n => n + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro n hn; simp only [Finset.mem_Ico] at hn; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; dsimp only at h; omega
      · intro m hm
        have hm' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hm)
        exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    have hGm_M : Gm X - Gm (M : ℝ) ≤ X := by
      by_cases hMX : (M : ℝ) = X
      · rw [hMX, sub_self]; exact hX_pos.le
      · have hlt : (M : ℝ) < X := lt_of_le_of_ne hM_le_X hMX
        have hM_e1 : Real.exp 1 ≤ (M : ℝ) :=
          ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 19)).trans hA_gt_e19).trans (by exact_mod_cast hAM)
        have hmv := exists_hasDerivAt_eq_slope Gm
          (fun t => t / Real.log t - (3 / 4 : ℝ) * t / (Real.log t) ^ 4) hlt
          (fun t ht => (hasDerivAt_pMomMinus t (hM_e1.trans ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => hasDerivAt_pMomMinus t (hM_e1.trans ht.1.le))
        rcases hmv with ⟨c, ⟨hMc, hcX⟩, hslope⟩
        have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) (hM_e1.trans hMc.le)
        have hlc1 : 1 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr (hM_e1.trans hMc.le)
        have hdiff_le1 : X - (M : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one X]
        have hd_le_X : c / Real.log c - (3 / 4 : ℝ) * c / (Real.log c) ^ 4 ≤ X := by
          have h1 : c / Real.log c ≤ c := div_le_self hc0.le hlc1
          have h2 : 0 ≤ (3 / 4 : ℝ) * c / (Real.log c) ^ 4 := by positivity
          linarith
        have hEq : Gm X - Gm (M : ℝ) = (c / Real.log c - (3 / 4 : ℝ) * c / (Real.log c) ^ 4) * (X - (M : ℝ)) := by
          field_simp [(sub_pos.mpr hlt).ne'] at hslope ⊢; linarith
        rw [hEq]
        have hdiff_nn : 0 ≤ X - (M : ℝ) := sub_nonneg.mpr hM_le_X
        calc (c / Real.log c - (3 / 4 : ℝ) * c / (Real.log c) ^ 4) * (X - (M : ℝ))
            ≤ X * (X - (M : ℝ)) := mul_le_mul_of_nonneg_right hd_le_X hdiff_nn
          _ ≤ X * 1 := mul_le_mul_of_nonneg_left hdiff_le1 hX_pos.le
          _ = X := mul_one X
    have hGm_A : Gm (A : ℝ) ≤ Real.exp 40 := by
      dsimp [Gm]
      have hlA : 19 ≤ Real.log (A : ℝ) := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 19) hA_gt_e19)).mpr hA_gt_e19
      have hfac : 1 / (2 * Real.log (A : ℝ)) + 1 / (4 * (Real.log (A : ℝ)) ^ 2) + 1 / (4 * (Real.log (A : ℝ)) ^ 3) ≤ 1 := by
        have h1 : 1 / (2 * Real.log (A : ℝ)) ≤ 1 / 38 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h2 : 1 / (4 * (Real.log (A : ℝ)) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have h3 : 1 / (4 * (Real.log (A : ℝ)) ^ 3) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg (Real.log (A : ℝ))])
        linarith
      calc (A : ℝ) ^ 2 * (1 / (2 * Real.log (A : ℝ)) + 1 / (4 * (Real.log (A : ℝ)) ^ 2) + 1 / (4 * (Real.log (A : ℝ)) ^ 3))
          ≤ (A : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
        _ = (A : ℝ) ^ 2 := mul_one _
        _ ≤ (Real.exp 20) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le_e20 2
        _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
    have hsum_ge := htel.ge.trans (Finset.sum_le_sum fun n hn => hstep_gm n (Finset.mem_Ico.mp hn).1)
    rw [hshift] at hsum_ge
    linarith
  -- Total deficit `≤ X^2 / SCALE`!
  have herr_tot : Real.exp 40 + X + 2 * B_R * (X / (r : ℝ)) + (2 * (r : ℝ)) * (X * Real.sqrt X) ≤ X ^ 2 * (1 / (SCALE : ℝ)) := by
    have hX2_pos : 0 < X ^ 2 := sq_pos_of_pos hX_pos
    have h1 : Real.exp 40 / X ^ 2 ≤ 1 / (20 : ℝ) ^ 10 := by
      have hX2_ge : Real.exp 120 ≤ X ^ 2 := by
        calc Real.exp 120 = Real.exp 60 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ X ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hX_ge60 2
      have hdiv : Real.exp 40 / X ^ 2 ≤ Real.exp (-80) := by
        rw [div_le_iff₀ hX2_pos]
        calc Real.exp 40 = Real.exp (-80) * Real.exp 120 := by rw [← Real.exp_add]; norm_num
          _ ≤ Real.exp (-80) * X ^ 2 := mul_le_mul_of_nonneg_left hX2_ge (Real.exp_pos _).le
      exact hdiv.trans (exp_neg_le_of_ge_30 (by norm_num))
    have h2 : X / X ^ 2 ≤ 1 / (20 : ℝ) ^ 10 := by
      rw [sq, div_mul_cancel_left₀ hX_pos.ne']
      exact (inv_anti₀ (Real.exp_pos 60) hX_ge60).trans (by rw [← Real.exp_neg]; exact exp_neg_le_of_ge_30 (by norm_num : (30 : ℝ) ≤ 60))
    have hsq_exp : (r : ℝ) * Real.exp (-(r : ℝ) / 2) ≤ 62 / (20 : ℝ) ^ 10 := by
      have hle : (r : ℝ) * Real.exp (-(r : ℝ) / 2) ≤ ((r : ℝ) + 2) * Real.exp (-(r : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith only []) (Real.exp_pos _).le
      exact hle.trans (linear_exp_neg_half_le_of_ge_60 hr60R)
    have hsq_id : Real.exp (-(r : ℝ) / 2) = (Real.sqrt X)⁻¹ := by
      rw [neg_div, Real.exp_neg, Real.exp_half]
    have h3 : (2 * B_R * (X / (r : ℝ))) / X ^ 2 ≤ (199 / 2500 : ℝ) * (62 / (20 : ℝ) ^ 10) := by
      have hrew : (2 * B_R * (X / (r : ℝ))) / X ^ 2 = (199 / 2500 : ℝ) * ((r : ℝ) * Real.exp (-(r : ℝ) / 2)) := by
        rw [hsq_id]; dsimp [B_R]
        have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
        have hr0 : (r : ℝ) ≠ 0 := by linarith
        field_simp [hX_pos.ne', hsq_pos.ne', hr0]
        rw [Real.sq_sqrt hX_pos.le]; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left hsq_exp (by norm_num)
    have h4 : ((2 * (r : ℝ)) * (X * Real.sqrt X)) / X ^ 2 ≤ 2 * (62 / (20 : ℝ) ^ 10) := by
      have hrew : ((2 * (r : ℝ)) * (X * Real.sqrt X)) / X ^ 2 = 2 * ((r : ℝ) * Real.exp (-(r : ℝ) / 2)) := by
        rw [hsq_id]
        have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
        field_simp [hX_pos.ne', hsq_pos.ne']
        rw [Real.sq_sqrt hX_pos.le]
      rw [hrew]; exact mul_le_mul_of_nonneg_left hsq_exp (by norm_num)
    have hnum : 1 / (20 : ℝ) ^ 10 + 1 / (20 : ℝ) ^ 10 + (199 / 2500 : ℝ) * (62 / (20 : ℝ) ^ 10) +
        2 * (62 / (20 : ℝ) ^ 10) ≤ 1 / (SCALE : ℝ) := by unfold SCALE; norm_num
    rw [← div_le_iff₀' hX2_pos]
    have hdiv_add : (Real.exp 40 + X + 2 * B_R * (X / (r : ℝ)) + (2 * (r : ℝ)) * (X * Real.sqrt X)) / X ^ 2 =
        Real.exp 40 / X ^ 2 + X / X ^ 2 + (2 * B_R * (X / (r : ℝ))) / X ^ 2 +
        ((2 * (r : ℝ)) * (X * Real.sqrt X)) / X ^ 2 := by ring
    linarith only [h1, h2, h3, h4, hnum, hdiv_add]
  have hGm_eq : Gm X = X ^ 2 * ((2 * (r : ℝ) ^ 2 + (r : ℝ) + 1) / (4 * (r : ℝ) ^ 3)) := by
    dsimp [Gm]; rw [hlogX]
    have hr0 : (r : ℝ) ≠ 0 := by linarith only [hr60R]
    field_simp [hr0]; ring
  have hpMom_le : (pMomFloor10 r : ℝ) / (SCALE : ℝ) ≤ (2 * (r : ℝ) ^ 2 + (r : ℝ) + 1) / (4 * (r : ℝ) ^ 3) - 1 / (SCALE : ℝ) := by
    have hp0' := hp0
    unfold pMomFloor10 at hp0' ⊢; dsimp only at hp0' ⊢
    split_ifs at hp0' ⊢ with hneg
    · omega
    · have hden_pos : (0 : ℤ) < 4 * (r : ℤ) * (r : ℤ) * (r : ℤ) := by positivity
      have hed := div_le_div_of_nonneg_right (ediv_real_le ((2 * (r : ℤ) * (r : ℤ) + (r : ℤ) + 1) * SCALE) hden_pos) hS.le
      have hrew : (((2 * (r : ℤ) * (r : ℤ) + (r : ℤ) + 1) * SCALE : ℤ) : ℝ) /
          ((4 * (r : ℤ) * (r : ℤ) * (r : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) =
          (2 * (r : ℝ) ^ 2 + (r : ℝ) + 1) / (4 * (r : ℝ) ^ 3) := by
        push_cast; field_simp [hS.ne', (show (r : ℝ) ≠ 0 by linarith only [hr60R])]
      have hcast : ((((2 * (r : ℤ) * (r : ℤ) + (r : ℤ) + 1) * SCALE) / (4 * (r : ℤ) * (r : ℤ) * (r : ℤ)) - 1 : ℤ) : ℝ) / (SCALE : ℝ) =
          ((((2 * (r : ℤ) * (r : ℤ) + (r : ℤ) + 1) * SCALE) / (4 * (r : ℤ) * (r : ℤ) * (r : ℤ)) : ℤ) : ℝ) / (SCALE : ℝ) - 1 / (SCALE : ℝ) := by
        push_cast; ring
      rw [hcast]; linarith only [hed, hrew]
  have hsum_ge : X ^ 2 * ((2 * (r : ℝ) ^ 2 + (r : ℝ) + 1) / (4 * (r : ℝ) ^ 3) - 1 / (SCALE : ℝ)) ≤
      ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (p : ℝ) := by
    linarith only [hsub_pp, habel, hrem_ge, hmain_ge, herr_tot, hGm_eq]
  exact (mul_le_mul_of_nonneg_left hpMom_le (sq_nonneg X)).trans hsum_ge

/-! ## 2. `computeVolumeRatioHi_sound` -/

theorem computeVolumeRatioHi_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {b zBin cutoff N : ℕ} {vrHi : ℤ}
    (heven : Even N) (hN_pos : 0 < N)
    (hlogN : Real.log (N : ℝ) ≤ (b : ℝ)) (hb60 : b ≤ 60000)
    (hz60 : 60 ≤ zBin * g.step) (hz_le : zBin ≤ cutoff)
    (hcut_max : cutoff ≤ g.maxBin) (hcut60 : cutoff * g.step ≤ 60000)
    (hvr : computeVolumeRatioHi g b g.step zBin cutoff = some vrHi) :
    let Z := Real.exp ((zBin * g.step : ℕ) : ℝ)
    let Zc := Real.exp ((cutoff * g.step : ℕ) : ℝ)
    sieveVolume N Zc / sieveVolume N Z ≤ (vrHi : ℝ) / (SCALE : ℝ) := by
  intro Z Zc
  have hS := SCALE_real_pos
  have hstep_ge2 : 2 ≤ g.step := by
    have h1 := hg; unfold checkSingleCoarseGrid at h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1; omega
  have hz1 : 1 ≤ zBin := by
    by_contra h0; have : zBin = 0 := by omega
    rw [this, zero_mul] at hz60; omega
  have hZ_gt2 : (2 : ℝ) < Z := by
    have h2 := twenty_pow_le_exp_three_mul 1
    exact (show (2 : ℝ) < (20 : ℝ) ^ 1 by norm_num).trans_le (h2.trans (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : 3 ≤ zBin * g.step))))
  have hZ_le_Zc : Z ≤ Zc := Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right g.step hz_le)
  unfold computeVolumeRatioHi at hvr
  cases hloop : computeVolumeRatioHi.loop g (cutoff - zBin) (zBin + 1) SCALE with
  | none => simp [hloop] at hvr
  | some prodHi =>
    simp only [hloop, Option.some.injEq] at hvr
    -- Step 1: Induction on `rem` over `Ico j0 (j0 + rem)` with `2 ≤ j0`
    have hloop_bd : ∀ (rem j0 : ℕ) (acc prodOut : ℤ),
        2 ≤ j0 → j0 + rem ≤ cutoff + 1 → 0 ≤ acc →
        computeVolumeRatioHi.loop g rem j0 acc = some prodOut →
        0 ≤ prodOut ∧
        ((acc : ℝ) / (SCALE : ℝ)) *
          (∏ j ∈ Finset.Ico j0 (j0 + rem),
            ∏ p ∈ binPrimes ((j - 1) * g.step) (j * g.step), (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤
          (prodOut : ℝ) / (SCALE : ℝ) := by
      intro rem
      induction rem with
      | zero =>
        intro j0 acc prodOut _ _ hacc hlp
        simp only [computeVolumeRatioHi.loop, Option.some.injEq] at hlp
        subst hlp; simp [hacc]
      | succ r' ihr =>
        intro j0 acc prodOut hj0 hle hacc hlp
        simp only [computeVolumeRatioHi.loop] at hlp
        cases hgb : g.bins.get j0 with
        | none => simp [hgb] at hlp
        | some bx =>
          simp only [hgb] at hlp
          have hj0_le_max : j0 ≤ g.maxBin := by omega
          have hj0_60 : j0 * g.step ≤ 60000 :=
            (Nat.mul_le_mul_right g.step (by omega : j0 ≤ cutoff)).trans hcut60
          have hbin := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega : 1 ≤ j0) hj0_le_max hj0_60 hgb
          have hj0_ne1 : (j0 == 1) = false := by simp [show j0 ≠ 1 by omega]
          simp only [hj0_ne1, Bool.false_eq_true, ↓reduceIte] at hbin
          have hsurv_bd : ∏ p ∈ binPrimes ((j0 - 1) * g.step) (j0 * g.step), (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
              (bx.survivalHi : ℝ) / (SCALE : ℝ) := hbin.2.2.2.2.2.2.2.2.2.1
          have hsurv_nn : 0 ≤ ∏ p ∈ binPrimes ((j0 - 1) * g.step) (j0 * g.step), (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
            Finset.prod_nonneg fun p hp => by
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
              have hle1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
              linarith
          have hbx_nn : (0 : ℤ) ≤ bx.survivalHi := nonneg_of_div_scale_nonneg (hsurv_nn.trans hsurv_bd)
          have hnext_nn : 0 ≤ ceilDiv (acc * bx.survivalHi) SCALE :=
            ceilDiv_nonneg_local (mul_nonneg hacc hbx_nn) (by unfold SCALE; decide)
          have hrec := ihr (j0 + 1) (ceilDiv (acc * bx.survivalHi) SCALE) prodOut (by omega) (by omega) hnext_nn hlp
          refine ⟨hrec.1, ?_⟩
          have hico : Finset.Ico j0 (j0 + (r' + 1)) = insert j0 (Finset.Ico (j0 + 1) ((j0 + 1) + r')) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnotmem : j0 ∉ Finset.Ico (j0 + 1) ((j0 + 1) + r') := by simp
          rw [hico, Finset.prod_insert hnotmem, ← mul_assoc]
          have hstep : ((acc : ℝ) / (SCALE : ℝ)) *
              (∏ p ∈ binPrimes ((j0 - 1) * g.step) (j0 * g.step), (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤
              (ceilDiv (acc * bx.survivalHi) SCALE : ℝ) / (SCALE : ℝ) := by
            have h1 : ((acc : ℝ) / (SCALE : ℝ)) *
                (∏ p ∈ binPrimes ((j0 - 1) * g.step) (j0 * g.step), (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤
                ((acc : ℝ) / (SCALE : ℝ)) * ((bx.survivalHi : ℝ) / (SCALE : ℝ)) :=
              mul_le_mul_of_nonneg_left hsurv_bd (div_nonneg (by exact_mod_cast hacc) hS.le)
            have hS_posZ : (0 : ℤ) < SCALE := by unfold SCALE; decide
            have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (acc * bx.survivalHi) hS_posZ) hS.le
            have hrew : (((acc * bx.survivalHi : ℤ) : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) =
                ((acc : ℝ) / (SCALE : ℝ)) * ((bx.survivalHi : ℝ) / (SCALE : ℝ)) := by push_cast; ring
            linarith
          have htail_nn : 0 ≤ ∏ j ∈ Finset.Ico (j0 + 1) ((j0 + 1) + r'),
              ∏ p ∈ binPrimes ((j - 1) * g.step) (j * g.step), (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
            Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun p hp => by
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
              have hle1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
              linarith
          exact (mul_le_mul_of_nonneg_right hstep htail_nn).trans hrec.2
    have h1 := hloop_bd (cutoff - zBin) (zBin + 1) SCALE prodHi (by omega) (by omega) (by unfold SCALE; decide) hloop
    rw [show zBin + 1 + (cutoff - zBin) = cutoff + 1 by omega, div_self hS.ne', one_mul] at h1
    -- Relate `∏_{p ∈ (Z, Zc]}` to `∏_{j ∈ Ico (zBin+1) (cutoff+1)} ∏_{p ∈ binPrimes}`
    have hprod_eq :
        (∏ p ∈ (Finset.range (Nat.floor Zc + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ Z < (p : ℝ)),
          (1 - (1 : ℝ) / ((p : ℝ) - 1))) =
        ∏ j ∈ Finset.Ico (zBin + 1) (cutoff + 1),
          ∏ p ∈ binPrimes ((j - 1) * g.step) (j * g.step), (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
      have hdisj : Set.PairwiseDisjoint (Finset.Ico (zBin + 1) (cutoff + 1) : Set ℕ)
          (fun j => binPrimes ((j - 1) * g.step) (j * g.step)) := by
        intro j₁ hj₁ j₂ hj₂ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
        simp only [binPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : j₁ * g.step ≤ (j₂ - 1) * g.step := Nat.mul_le_mul_right g.step (by omega)
          have hfl : Nat.floor (Real.exp ((j₁ * g.step : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (((j₂ - 1) * g.step : ℕ) : ℝ)) :=
            Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hle))
          omega
        · have hle : j₂ * g.step ≤ (j₁ - 1) * g.step := Nat.mul_le_mul_right g.step (by omega)
          have hfl : Nat.floor (Real.exp ((j₂ * g.step : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (((j₁ - 1) * g.step : ℕ) : ℝ)) :=
            Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hle))
          omega
      rw [← Finset.prod_biUnion hdisj]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico, binPrimes, Finset.mem_Ioc]
      constructor
      · rintro ⟨hp_lt, hp_pr, hp3, hp_gtZ⟩
        have hflZ_lt : Nat.floor Z < p := Nat.cast_lt.mp ((Nat.floor_le (Real.exp_pos _).le).trans_lt hp_gtZ)
        have hp_le_flZc : p ≤ Nat.floor Zc := by omega
        have hex : ∃ j, zBin + 1 ≤ j ∧ j ≤ cutoff ∧ p ≤ Nat.floor (Real.exp ((j * g.step : ℕ) : ℝ)) :=
          ⟨cutoff, by
            by_cases heq : zBin = cutoff
            · subst heq; dsimp [Z, Zc] at hflZ_lt hp_le_flZc; omega
            · omega, le_rfl, hp_le_flZc⟩
        let j0 := Nat.find hex
        have hj0_spec := Nat.find_spec hex
        have hj0_min : ∀ m < j0, ¬ (zBin + 1 ≤ m ∧ m ≤ cutoff ∧ p ≤ Nat.floor (Real.exp ((m * g.step : ℕ) : ℝ))) :=
          fun m hm => Nat.find_min hex hm
        have hgt_prev : Nat.floor (Real.exp (((j0 - 1) * g.step : ℕ) : ℝ)) < p := by
          by_cases heq : j0 = zBin + 1
          · rw [heq, show zBin + 1 - 1 = zBin by omega]; exact hflZ_lt
          · have hnot := hj0_min (j0 - 1) (by omega)
            have h1' : zBin + 1 ≤ j0 - 1 := by omega
            have h2' : j0 - 1 ≤ cutoff := by omega
            by_contra hle; push Not at hle; exact hnot ⟨h1', h2', hle⟩
        exact ⟨j0, ⟨hj0_spec.1, by omega⟩, ⟨hgt_prev, hj0_spec.2.2⟩, hp_pr, hp3⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, ⟨hp1, hp2⟩, hp_pr, hp3⟩
        have hfl_le : Nat.floor (Real.exp ((j * g.step : ℕ) : ℝ)) ≤ Nat.floor Zc :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right g.step (by omega : j ≤ cutoff)))
        have hflZ_le : Nat.floor Z ≤ Nat.floor (Real.exp (((j - 1) * g.step : ℕ) : ℝ)) :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right g.step (by omega : zBin ≤ j - 1)))
        have hZ_lt_p : Z < (p : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Z) (by exact_mod_cast (by omega : Nat.floor Z + 1 ≤ p))
        exact ⟨by omega, hp_pr, hp3, hZ_lt_p⟩
    -- Step 2: Bound `missing_factor` by `(SCALE + ceilDiv b (zBin * g.step) + 2) / SCALE`
    have hzlog_gt : Real.log 2 < ((zBin * g.step : ℕ) : ℝ) := by
      have h1' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have h2' : (60 : ℝ) ≤ ((zBin * g.step : ℕ) : ℝ) := by exact_mod_cast hz60
      linarith
    have hmiss := missing_factor_analytic_bound hN_pos (zs := Zc) hzlog_gt hlogN
    set zlog : ℝ := ((zBin * g.step : ℕ) : ℝ)
    set x : ℝ := ((b : ℝ) / zlog) * (Real.exp (-zlog) / (1 - 2 * Real.exp (-zlog)))
    have hzlog60 : (60 : ℝ) ≤ zlog := by dsimp [zlog]; exact_mod_cast hz60
    have hexp_neg60 : Real.exp (-zlog) ≤ 1 / (20 : ℝ) ^ 20 := by
      have h1' : Real.exp (-zlog) ≤ Real.exp (-60) := Real.exp_le_exp.mpr (by linarith)
      have h2' : Real.exp (-60) = Real.exp (-30) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h3' : Real.exp (-30) ≤ 1 / (20 : ℝ) ^ 10 := exp_neg_le_of_ge_30 (by norm_num : (30 : ℝ) ≤ 30)
      have h4' : Real.exp (-30) ^ 2 ≤ (1 / (20 : ℝ) ^ 10) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h3' 2
      have h5' : (1 / (20 : ℝ) ^ 10) ^ 2 = 1 / (20 : ℝ) ^ 20 := by norm_num
      linarith
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - 2 * Real.exp (-zlog) := by
      have : (2 : ℝ) * (1 / (20 : ℝ) ^ 20) ≤ 1 / 2 := by norm_num
      linarith
    have hx_nn : 0 ≤ x := by
      dsimp [x]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith))
        (div_nonneg (Real.exp_pos _).le (by linarith))
    have hx_le : x ≤ ((b : ℝ) / zlog) * (2 / (20 : ℝ) ^ 20) := by
      dsimp [x]
      have hfrac : Real.exp (-zlog) / (1 - 2 * Real.exp (-zlog)) ≤ 2 / (20 : ℝ) ^ 20 := by
        calc Real.exp (-zlog) / (1 - 2 * Real.exp (-zlog))
            ≤ (1 / (20 : ℝ) ^ 20) / (1 / 2 : ℝ) :=
              div_le_div₀ (by positivity) hexp_neg60 (by norm_num) hden_ge
          _ = 2 / (20 : ℝ) ^ 20 := by ring
      exact mul_le_mul_of_nonneg_left hfrac (div_nonneg (Nat.cast_nonneg _) (by linarith))
    have hbz_le : (b : ℝ) / zlog ≤ 1000 := by
      have hbR : (b : ℝ) ≤ 60000 := by exact_mod_cast hb60
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < zlog)]; linarith
    have hx_half : x ≤ 1 / 2 := by
      have h1' : (1000 : ℝ) * (2 / (20 : ℝ) ^ 20) ≤ 1 / 2 := by norm_num
      exact hx_le.trans ((mul_le_mul_of_nonneg_right hbz_le (by positivity)).trans h1')
    have hexp_x : Real.exp x ≤ 1 + 2 * x := by
      have h1mx : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have hprod : Real.exp x * (1 - x) ≤ 1 := by
        calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
              mul_le_mul_of_nonneg_left h1mx (Real.exp_pos _).le
          _ = Real.exp (x + -x) := (Real.exp_add _ _).symm
          _ = 1 := by simp
      have hle_inv : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀ (by linarith)).mpr hprod
      have hinv_le : 1 / (1 - x) ≤ 1 + 2 * x := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact hle_inv.trans hinv_le
    have h2x_le : 2 * x ≤ (ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) + 2 : ℝ) / (SCALE : ℝ) := by
      have h4_le : 4 / (20 : ℝ) ^ 20 ≤ 1 / (SCALE : ℝ) := by unfold SCALE; norm_num
      have hz_posZ : (0 : ℤ) < ((zBin * g.step : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < zBin * g.step)
      have hcd := le_ceilDiv_real (b : ℤ) hz_posZ
      have hbz_cd : (b : ℝ) / zlog ≤ (ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) : ℝ) := by
        dsimp [zlog]; simpa using hcd
      have h1' : 2 * x ≤ ((b : ℝ) / zlog) * (4 / (20 : ℝ) ^ 20) := by linarith
      have h2' : ((b : ℝ) / zlog) * (4 / (20 : ℝ) ^ 20) ≤ (ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) := by
        calc ((b : ℝ) / zlog) * (4 / (20 : ℝ) ^ 20)
            ≤ ((b : ℝ) / zlog) * (1 / (SCALE : ℝ)) :=
              mul_le_mul_of_nonneg_left h4_le (div_nonneg (Nat.cast_nonneg _) (by linarith))
          _ = ((b : ℝ) / zlog) / (SCALE : ℝ) := by ring
          _ ≤ (ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right hbz_cd hS.le
      have h3' : (ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) ≤
          (ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) + 2 : ℝ) / (SCALE : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hS.le
      exact h1'.trans (h2'.trans h3')
    have hmiss_le :
        (∏ p ∈ (Finset.range (Nat.floor Zc + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
          ((SCALE + ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) + 2 : ℤ) : ℝ) / (SCALE : ℝ) := by
      have hrew : ((SCALE + ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) + 2 : ℤ) : ℝ) / (SCALE : ℝ) =
          1 + (ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) + 2 : ℝ) / (SCALE : ℝ) := by
        push_cast; field_simp [hS.ne']; ring
      rw [hrew]
      exact hmiss.trans (hexp_x.trans (by linarith))
    -- Step 3: Combine via `sieveVolume_ratio_split` and `le_ceilDiv_real`
    rw [sieveVolume_ratio_split heven hZ_gt2.le hZ_le_Zc, hprod_eq]
    have hP1_nn : 0 ≤ ∏ j ∈ Finset.Ico (zBin + 1) (cutoff + 1),
        ∏ p ∈ binPrimes ((j - 1) * g.step) (j * g.step), (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
        have hle1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
    have hP2_nn : 0 ≤ ∏ p ∈ (Finset.range (Nat.floor Zc + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
        exact div_nonneg (by linarith) (by linarith)
    have hmul := mul_le_mul h1.2 hmiss_le hP2_nn (div_nonneg (by exact_mod_cast h1.1) hS.le)
    have hS_posZ : (0 : ℤ) < SCALE := by unfold SCALE; decide
    have hcd := div_le_div_of_nonneg_right
      (le_ceilDiv_real (prodHi * (SCALE + ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) + 2)) hS_posZ) hS.le
    have hrew : ((prodHi : ℝ) / (SCALE : ℝ)) *
        (((SCALE + ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) + 2 : ℤ) : ℝ) / (SCALE : ℝ)) =
        (((prodHi * (SCALE + ceilDiv (b : ℤ) ((zBin * g.step : ℕ) : ℤ) + 2) : ℤ) : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) := by
      push_cast; ring
    rw [← hvr]
    exact hmul.trans (hrew.le.trans hcd)

/-! ## 3. Spectral Envelope Soundness (`computeEnvAlpha1U_sound`, `evalCoarseSingleEnv_sound`) -/

private lemma sum_Icc_rpow_neg_le_integral_local {m₀ M : ℕ} {α : ℝ} (hm₀ : 1 ≤ m₀) (hα : 1 < α) :
    ∑ m ∈ Finset.Icc m₀ M, ((m : ℝ) ^ (-α)) ≤
      (m₀ : ℝ) ^ (-α) + (m₀ : ℝ) ^ (1 - α) / (α - 1) := by
  by_cases hle : m₀ ≤ M
  · have hstep : ∀ k : ℕ, 1 ≤ k →
        ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-α) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hmono : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ x ^ (-α) := by
        intro x hx
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos hx.1) hx.2 (by linarith)
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
        exact (Real.continuousAt_rpow_const x (-α) (Or.inl (lt_of_lt_of_le hk_pos hx.1).ne')).continuousWithinAt
      have hle_int := intervalIntegral.integral_mono_on (by push_cast; linarith)
        intervalIntegrable_const hint (fun x hx => hmono x (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]; exact hx))
      simpa [intervalIntegral.integral_const] using hle_int
    have hsplit : ∑ m ∈ Finset.Icc m₀ M, (m : ℝ) ^ (-α) =
        (m₀ : ℝ) ^ (-α) + ∑ m ∈ Finset.Icc (m₀ + 1) M, (m : ℝ) ^ (-α) := by
      have hm₀_mem : m₀ ∈ Finset.Icc m₀ M := Finset.mem_Icc.mpr ⟨le_rfl, hle⟩
      rw [← Finset.add_sum_erase _ _ hm₀_mem]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hsplit]
    refine add_le_add le_rfl ?_
    have hsum_int :
        ∑ m ∈ Finset.Icc (m₀ + 1) M, (m : ℝ) ^ (-α) ≤ ∫ x in (m₀ : ℝ)..(M : ℝ), x ^ (-α) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle hsplit
      induction d with
      | zero => simp
      | succ d' ihd =>
        have hI : Finset.Icc (m₀ + 1) (m₀ + (d' + 1)) =
            insert (m₀ + (d' + 1)) (Finset.Icc (m₀ + 1) (m₀ + d')) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn : m₀ + (d' + 1) ∉ Finset.Icc (m₀ + 1) (m₀ + d') := by
          simp only [Finset.mem_Icc]; omega
        rw [hI, Finset.sum_insert hn]
        have hcast1 : ((m₀ + (d' + 1) : ℕ) : ℝ) = (((m₀ + d') + 1 : ℕ) : ℝ) := by push_cast; ring
        have hs1 := hstep (m₀ + d') (by omega)
        have hint1 : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume (m₀ : ℝ) ((m₀ + d' : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable fun x hx => ?_
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : m₀ ≤ m₀ + d'))] at hx
          have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hm₀ : (0 : ℝ) < (m₀ : ℝ)) hx.1
          exact (Real.continuousAt_rpow_const x (-α) (Or.inl hx0.ne')).continuousWithinAt
        have hint2 : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume ((m₀ + d' : ℕ) : ℝ) ((m₀ + (d' + 1) : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable fun x hx => ?_
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : m₀ + d' ≤ m₀ + (d' + 1)))] at hx
          have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < m₀ + d') : (0 : ℝ) < ((m₀ + d' : ℕ) : ℝ)) hx.1
          exact (Real.continuousAt_rpow_const x (-α) (Or.inl hx0.ne')).continuousWithinAt
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        rw [hcast1]
        linarith
    have hint_eval : ∫ x in (m₀ : ℝ)..(M : ℝ), x ^ (-α) ≤ (m₀ : ℝ) ^ (1 - α) / (α - 1) := by
      have hne : -α ≠ -1 := by linarith
      have h0not : (0 : ℝ) ∉ Set.uIcc (m₀ : ℝ) (M : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hle)]; intro h
        have : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
        linarith [h.1]
      rw [integral_rpow (Or.inr ⟨hne, h0not⟩)]
      have hM_nn : 0 ≤ (M : ℝ) ^ (-α + 1) := Real.rpow_nonneg (Nat.cast_nonneg M) _
      have heq1 : -α + 1 = 1 - α := by ring
      have heq2 : ((M : ℝ) ^ (1 - α) - (m₀ : ℝ) ^ (1 - α)) / (1 - α) =
          (m₀ : ℝ) ^ (1 - α) / (α - 1) - (M : ℝ) ^ (1 - α) / (α - 1) := by
        have h1 : 1 - α = -(α - 1) := by ring
        rw [h1]; field_simp [(show α - 1 ≠ 0 by linarith)]; ring
      rw [heq1, heq2]
      have : 0 ≤ (M : ℝ) ^ (1 - α) / (α - 1) := div_nonneg (heq1 ▸ hM_nn) (by linarith)
      linarith
    exact hsum_int.trans hint_eval
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hm0_nn : 0 ≤ (m₀ : ℝ) := Nat.cast_nonneg _
    exact add_nonneg (Real.rpow_nonneg hm0_nn _) (div_nonneg (Real.rpow_nonneg hm0_nn _) (by linarith))

private lemma norm_trapezoid_primePowers_le_large {a b wLo wHi : ℝ}
    (hlo300 : 300 ≤ a - wLo)
    {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    let lo := a - wLo
    let hi := b + wHi
    let M : ℕ := Nat.floor (Real.exp hi)
    let term : ℕ → ℂ := fun n =>
      (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) : ℝ) : ℂ) *
        ψ (n : ZMod f) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))
    ‖∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n‖ ≤
      (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
            (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
      1 / (2 * (SCALE : ℝ)) := by
  intro lo hi M term
  have hlo_pos : 0 < lo := by linarith
  have hterm_norm : ∀ n : ℕ, 2 ≤ n →
      ‖term n‖ ≤ (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := fun n hn => by
    have hn_pos : 0 < n := by omega
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hfac_nn : 0 ≤ (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) :=
      mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le)
        (trapezoidWindow_nonneg _ _ _ _ _)
    dsimp [term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_nn,
      Complex.norm_natCast_cpow_of_pos hn_pos]
    have hre : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
    rw [hre]
    calc _ ≤ ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
                trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) * 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hfac_nn)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = _ := by ring
  let S_pp : Finset ℕ := (Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime ∧ lo < Real.log (n : ℝ))
  have hsum_pp : ∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n = ∑ n ∈ S_pp, term n := by
    symm
    refine Finset.sum_subset (fun n hn => by
      simp only [S_pp, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2.1⟩) fun n hn hnot => ?_
    obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hn
    by_cases hpp_n : IsPrimePow n
    · have hle : Real.log (n : ℝ) ≤ lo := by
        by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hnI, hpp_n, hnp, not_le.mp hgt⟩)
      dsimp [term]; rw [trapezoidWindow_eq_zero_of_le hle]; simp
    · dsimp [term]; rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp_n]; simp
  rw [hsum_pp]
  let Kmax : ℕ := max 101 M
  let pairSet : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 M ×ˢ Finset.Icc 2 Kmax).filter fun pk => pk.1.Prime ∧ pk.1 ^ pk.2 ∈ S_pp
  have hbij : ∑ n ∈ S_pp, ‖term n‖ ≤ ∑ pk ∈ pairSet, (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) := by
    have hmap : S_pp ⊆ pairSet.image (fun pk => pk.1 ^ pk.2) := fun n hn => by
      obtain ⟨hnI, hpp_n, hnp, _⟩ := Finset.mem_filter.mp hn
      rcases (isPrimePow_nat_iff n).mp hpp_n with ⟨p, k, hp, hk0, rfl⟩
      have hk2 : 2 ≤ k := by
        by_contra h
        have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one] at hnp
        exact hnp hp
      have hpM : p ≤ M := (Nat.le_self_pow (by omega) p).trans (Finset.mem_Icc.mp hnI).2
      have hkM : k ≤ Kmax := le_trans (by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h3 : p ^ k ≤ M := (Finset.mem_Icc.mp hnI).2
        omega) (le_max_right 101 M)
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpM⟩, Finset.mem_Icc.mpr ⟨hk2, hkM⟩⟩, hp, hn⟩, rfl⟩
    have hinj : ∀ pk₁ ∈ pairSet, ∀ pk₂ ∈ pairSet, pk₁.1 ^ pk₁.2 = pk₂.1 ^ pk₂.2 → pk₁ = pk₂ := by
      intro ⟨p₁, k₁⟩ h1 ⟨p₂, k₂⟩ h2 heq
      have hp1 := (Finset.mem_filter.mp h1).2.1
      have hp2 := (Finset.mem_filter.mp h2).2.1
      have hk1 : 0 < k₁ := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).1; omega
      have hk2 : 0 < k₂ := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).1; omega
      have hp_eq : p₁ = p₂ := by
        have hdvd : p₁ ∣ p₂ ^ k₂ := heq ▸ dvd_pow_self p₁ hk1.ne'
        exact (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp (hp1.dvd_of_dvd_pow hdvd)
      subst hp_eq
      have hk_eq : k₁ = k₂ := Nat.pow_right_injective hp1.two_le heq
      subst hk_eq; rfl
    have hterm_pk : ∀ pk ∈ pairSet, ‖term (pk.1 ^ pk.2)‖ ≤ (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) := by
      intro ⟨p, k⟩ hpk
      have hp := (Finset.mem_filter.mp hpk).2.1
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpk).1).2).1
      have hpk2 : 2 ≤ p ^ k := hp.two_le.trans (Nat.le_self_pow (by omega) p)
      refine (hterm_norm (p ^ k) hpk2).trans ?_
      have hlam : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hlog_pk : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have hlp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      have hratio : Real.log (p : ℝ) / ((k : ℝ) * Real.log (p : ℝ)) = 1 / (k : ℝ) := by
        field_simp [hlp_ne]
      rw [hlam, hlog_pk, hratio]
      have hw1 := trapezoidWindow_le_one a b wLo wHi ((k : ℝ) * Real.log (p : ℝ))
      have hrpow : ((p ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (p : ℝ) ^ (-((k : ℝ) / 2)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p)]
        congr 1; ring
      rw [hrpow]
      have h1 : (1 / (k : ℝ)) * trapezoidWindow a b wLo wHi ((k : ℝ) * Real.log (p : ℝ)) ≤ 1 / (k : ℝ) :=
        mul_le_of_le_one_right (by positivity) hw1
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    calc ∑ n ∈ S_pp, ‖term n‖
        ≤ ∑ n ∈ pairSet.image (fun pk => pk.1 ^ pk.2), ‖term n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => norm_nonneg _)
      _ = ∑ pk ∈ pairSet, ‖term (pk.1 ^ pk.2)‖ := Finset.sum_image hinj
      _ ≤ ∑ pk ∈ pairSet, (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) := Finset.sum_le_sum hterm_pk
  have hpair_split :
      ∑ pk ∈ pairSet, (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) =
      (∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2)))) +
      (∑ pk ∈ pairSet.filter (fun pk => pk.2 ≠ 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2)))) :=
    (Finset.sum_filter_add_sum_filter_not pairSet (fun pk => pk.2 = 2) _).symm
  have hk2_bd :
      ∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) ≤
        (1 / 2 : ℝ) *
          ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)),
            (1 : ℝ) / (p : ℝ) := by
    let P2 : Finset ℕ := (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ))
    have hsub2 : pairSet.filter (fun pk => pk.2 = 2) ⊆ P2.image (fun p => (p, 2)) := by
      intro ⟨p, k⟩ hpk
      obtain ⟨hpk', rfl⟩ := Finset.mem_filter.mp hpk
      obtain ⟨_, hp, hmemS⟩ := Finset.mem_filter.mp hpk'
      obtain ⟨hI, _, _, hlog_gt⟩ := Finset.mem_filter.mp hmemS
      have hp2_le : (p : ℝ) ^ 2 ≤ Real.exp hi :=
        (by exact_mod_cast (Finset.mem_Icc.mp hI).2 : ((p ^ 2 : ℕ) : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le (Real.exp_pos _).le) |> fun h => by
          simpa [Nat.cast_pow] using h
      have hp_le : p ≤ Nat.floor (Real.exp (hi / 2)) := by
        refine Nat.le_floor ?_
        have hsq : (p : ℝ) ≤ Real.sqrt (Real.exp hi) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg p)]; exact Real.sqrt_le_sqrt hp2_le
        rwa [← Real.exp_half] at hsq
      have hlog_p : lo / 2 ≤ Real.log (p : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow] at hlog_gt; push_cast at hlog_gt; linarith
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp, hlog_p⟩, rfl⟩
    have hstep1 : ∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) ≤
        ∑ pk ∈ P2.image (fun p => (p, (2 : ℕ))), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun pk _ _ =>
        mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hstep2 : ∑ pk ∈ P2.image (fun p => (p, (2 : ℕ))), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) =
        ∑ p ∈ P2, (1 / ((2 : ℕ) : ℝ)) * ((p : ℝ) ^ (-(((2 : ℕ) : ℝ) / 2))) :=
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)
    have hstep3 : ∑ p ∈ P2, (1 / ((2 : ℕ) : ℝ)) * ((p : ℝ) ^ (-(((2 : ℕ) : ℝ) / 2))) =
        (1 / 2 : ℝ) * ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; norm_num; rw [Real.rpow_neg_one]
    exact hstep1.trans (hstep2.trans hstep3).le
  have hk3_bd :
      ∑ pk ∈ pairSet.filter (fun pk => pk.2 ≠ 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) ≤
        1 / (2 * (SCALE : ℝ)) := by
    have hgroup :
        ∑ pk ∈ pairSet.filter (fun pk => pk.2 ≠ 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) ≤
        ∑ k ∈ Finset.Icc (3 : ℕ) Kmax,
          (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M,
            (m : ℝ) ^ (-((k : ℝ) / 2)) := by
      have hsub : pairSet.filter (fun pk => pk.2 ≠ 2) ⊆
          (Finset.Icc (3 : ℕ) Kmax).biUnion (fun k => (Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M).image (fun m => (m, k))) := by
        intro ⟨p, k⟩ hpk
        obtain ⟨hpk', hne2⟩ := Finset.mem_filter.mp hpk
        obtain ⟨hprod, hp, hmemS⟩ := Finset.mem_filter.mp hpk'
        obtain ⟨hpI, hkI⟩ := Finset.mem_product.mp hprod
        have hk3 : 3 ≤ k := by have := (Finset.mem_Icc.mp hkI).1; omega
        have hkK : k ≤ Kmax := (Finset.mem_Icc.mp hkI).2
        have hlog_gt := (Finset.mem_filter.mp hmemS).2.2.2
        have hp_ge_exp : Real.exp (lo / (k : ℝ)) ≤ (p : ℝ) := by
          have h1 : lo < (k : ℝ) * Real.log (p : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow] at hlog_gt; exact hlog_gt
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have h2 : lo / (k : ℝ) ≤ Real.log (p : ℝ) := (div_le_iff₀ hk_pos).mpr (by linarith)
          have h3 := Real.exp_le_exp.mpr h2
          rwa [Real.exp_log (Nat.cast_pos.mpr hp.pos)] at h3
        have hp_ceil : Nat.ceil (Real.exp (lo / (k : ℝ))) ≤ p := Nat.ceil_le.mpr hp_ge_exp
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk3, hkK⟩,
          Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr ⟨max_le hp.two_le hp_ceil, (Finset.mem_Icc.mp hpI).2⟩, rfl⟩⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (3 : ℕ) Kmax : Set ℕ)
          (fun k => (Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M).image (fun m => (m, k))) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro pk h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
      calc ∑ pk ∈ pairSet.filter (fun pk => pk.2 ≠ 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2)))
          ≤ ∑ pk ∈ (Finset.Icc (3 : ℕ) Kmax).biUnion (fun k => (Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M).image (fun m => (m, k))),
              (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
              mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = ∑ k ∈ Finset.Icc (3 : ℕ) Kmax,
              ∑ pk ∈ (Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M).image (fun m => (m, k)),
                (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) := Finset.sum_biUnion hdisj
        _ = ∑ k ∈ Finset.Icc (3 : ℕ) Kmax,
              (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M,
                (m : ℝ) ^ (-((k : ℝ) / 2)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1), Finset.mul_sum]
    have hK_split : Finset.Icc (3 : ℕ) Kmax = Finset.Icc (3 : ℕ) 100 ∪ Finset.Icc (101 : ℕ) Kmax := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]
      have hK101 : 101 ≤ Kmax := le_max_left 101 M; omega
    have hK_disj : Disjoint (Finset.Icc (3 : ℕ) 100) (Finset.Icc (101 : ℕ) Kmax) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hlow : ∑ k ∈ Finset.Icc (3 : ℕ) 100,
        (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M, (m : ℝ) ^ (-((k : ℝ) / 2)) ≤
        300 / (20 : ℝ) ^ 16 := by
      have hpt : ∀ k ∈ Finset.Icc (3 : ℕ) 100,
          (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M, (m : ℝ) ^ (-((k : ℝ) / 2)) ≤
            3 / (20 : ℝ) ^ 16 := fun k hk => by
        have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have hα : (1 : ℝ) < (k : ℝ) / 2 := by linarith
        set m₀ := max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))
        have hm0_1 : 1 ≤ m₀ := le_trans (by decide) (le_max_left _ _)
        have hm0_ge : Real.exp (lo / (k : ℝ)) ≤ (m₀ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
        have hint := sum_Icc_rpow_neg_le_integral_local (M := M) hm0_1 hα
        have h1 : (m₀ : ℝ) ^ (-((k : ℝ) / 2)) ≤ Real.exp (-lo / 2) := by
          have hle := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hm0_ge (by linarith : -((k : ℝ) / 2) ≤ 0)
          rw [← Real.exp_mul] at hle
          have heq : lo / (k : ℝ) * -((k : ℝ) / 2) = -lo / 2 := by field_simp [(by linarith : (k : ℝ) ≠ 0)]
          rwa [heq] at hle
        have h2 : (m₀ : ℝ) ^ (1 - (k : ℝ) / 2) ≤ Real.exp (-lo / 6) := by
          have hle := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hm0_ge (by linarith : 1 - (k : ℝ) / 2 ≤ 0)
          rw [← Real.exp_mul] at hle
          have hexp_le : lo / (k : ℝ) * (1 - (k : ℝ) / 2) ≤ -lo / 6 := by
            have hinv : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3R
            have heq : lo / (k : ℝ) * (1 - (k : ℝ) / 2) = lo * (1 / (k : ℝ) - 1 / 2) := by
              field_simp [(by linarith : (k : ℝ) ≠ 0)]
            rw [heq]; nlinarith
          exact hle.trans (Real.exp_le_exp.mpr hexp_le)
        have hden_ge : (1 / 2 : ℝ) ≤ (k : ℝ) / 2 - 1 := by linarith
        have h3 : (m₀ : ℝ) ^ (1 - (k : ℝ) / 2) / ((k : ℝ) / 2 - 1) ≤ 2 * Real.exp (-lo / 6) := by
          calc (m₀ : ℝ) ^ (1 - (k : ℝ) / 2) / ((k : ℝ) / 2 - 1)
              ≤ Real.exp (-lo / 6) / (1 / 2 : ℝ) :=
                div_le_div₀ (Real.exp_pos _).le h2 (by norm_num) hden_ge
            _ = 2 * Real.exp (-lo / 6) := by ring
        have hexp_e16 : Real.exp (-lo / 6) ≤ 1 / (20 : ℝ) ^ 16 := by
          have h48 : (48 : ℝ) ≤ lo / 6 := by linarith
          have h20 := twenty_pow_le_exp_three_mul 16
          have hle : (20 : ℝ) ^ 16 ≤ Real.exp (lo / 6) :=
            h20.trans (Real.exp_le_exp.mpr (by
              have : ((3 * 16 : ℕ) : ℝ) = 48 := by norm_num
              linarith))
          rw [neg_div, Real.exp_neg, one_div]
          exact inv_anti₀ (by positivity) hle
        have hexp_half : Real.exp (-lo / 2) ≤ Real.exp (-lo / 6) :=
          Real.exp_le_exp.mpr (by linarith)
        have hinvk : 1 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        calc (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc m₀ M, (m : ℝ) ^ (-((k : ℝ) / 2))
            ≤ 1 * (Real.exp (-lo / 6) + 2 * Real.exp (-lo / 6)) :=
              mul_le_mul hinvk (by linarith) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_one
          _ = 3 * Real.exp (-lo / 6) := by ring
          _ ≤ 3 * (1 / (20 : ℝ) ^ 16) := by linarith
          _ = 3 / (20 : ℝ) ^ 16 := by ring
      calc ∑ k ∈ Finset.Icc (3 : ℕ) 100, _
          ≤ ∑ _k ∈ Finset.Icc (3 : ℕ) 100, (3 / (20 : ℝ) ^ 16) := Finset.sum_le_sum hpt
        _ = ((Finset.Icc (3 : ℕ) 100).card : ℝ) * (3 / (20 : ℝ) ^ 16) := by simp
        _ ≤ 100 * (3 / (20 : ℝ) ^ 16) := by
            have hcard : (Finset.Icc (3 : ℕ) 100).card ≤ 100 := by decide
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 300 / (20 : ℝ) ^ 16 := by ring
    have hhigh : ∑ k ∈ Finset.Icc (101 : ℕ) Kmax,
        (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M, (m : ℝ) ^ (-((k : ℝ) / 2)) ≤
        4 / (2 : ℝ) ^ 50 := by
      set r : ℝ := (Real.sqrt 2)⁻¹
      have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
      have hr_le : r ≤ 3 / 4 := by
        dsimp [r]; rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        have : (4 / 3 : ℝ) ^ 2 ≤ 2 := by norm_num
        calc (3 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
          _ = Real.sqrt ((4 / 3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt this
      have hpt : ∀ k ∈ Finset.Icc (101 : ℕ) Kmax,
          (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M, (m : ℝ) ^ (-((k : ℝ) / 2)) ≤
            r ^ k := fun k hk => by
        have hk101 : 101 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkR : (101 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk101
        have hsub_m : Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M ⊆ Finset.Icc 2 M := fun m hm =>
          Finset.mem_Icc.mpr ⟨(le_max_left 2 _).trans (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩
        have h1 : (∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M, (m : ℝ) ^ (-((k : ℝ) / 2))) ≤
            ∑ m ∈ Finset.Icc 2 M, (m : ℝ) ^ (-((k : ℝ) / 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have h2 := sum_Icc_rpow_neg_le_integral_local (m₀ := 2) (M := M) (α := (k : ℝ) / 2) (by decide) (by linarith)
        have hpow2 : ((2 : ℕ) : ℝ) ^ (-((k : ℝ) / 2)) = r ^ k := by
          push_cast; dsimp [r]
          rw [inv_pow, Real.rpow_neg (by norm_num), inv_inj,
            ← Real.rpow_natCast (Real.sqrt 2) k, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have hpow2b : ((2 : ℕ) : ℝ) ^ (1 - (k : ℝ) / 2) = 2 * r ^ k := by
          rw [show 1 - (k : ℝ) / 2 = 1 + -((k : ℝ) / 2) by ring, Real.rpow_add (by norm_num),
            Real.rpow_one, hpow2]; push_cast; ring
        have hden : (1 : ℝ) ≤ (k : ℝ) / 2 - 1 := by linarith
        have hsum_le : ∑ m ∈ Finset.Icc 2 M, (m : ℝ) ^ (-((k : ℝ) / 2)) ≤ 3 * r ^ k := by
          rw [hpow2, hpow2b] at h2
          have : (2 * r ^ k) / ((k : ℝ) / 2 - 1) ≤ 2 * r ^ k := div_le_self (by positivity) hden
          linarith
        have h3k : (1 / (k : ℝ)) * (3 * r ^ k) ≤ r ^ k := by
          have hle1 : 3 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc (1 / (k : ℝ)) * (3 * r ^ k) = (3 / (k : ℝ)) * r ^ k := by ring
            _ ≤ 1 * r ^ k := mul_le_mul_of_nonneg_right hle1 (pow_nonneg hr_pos.le k)
            _ = r ^ k := one_mul _
        exact (mul_le_mul_of_nonneg_left (h1.trans hsum_le) (by positivity)).trans h3k
      have hgeom : ∑ k ∈ Finset.Icc (101 : ℕ) Kmax, r ^ k ≤ r ^ 100 / (1 - r) := by
        have hsub_r : Finset.Icc (101 : ℕ) Kmax ⊆ Finset.Ico 100 (Kmax + 1) := fun k hk => by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
        have h1 : ∑ k ∈ Finset.Icc (101 : ℕ) Kmax, r ^ k ≤ ∑ k ∈ Finset.Ico 100 (Kmax + 1), r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun k _ _ => pow_nonneg hr_pos.le k)
        have hK100 : 100 ≤ Kmax + 1 := by have := le_max_left 101 M; omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hK100
        rw [hd] at h1
        have hshift : ∑ k ∈ Finset.Ico 100 (100 + d), r ^ k = r ^ 100 * ∑ i ∈ Finset.range d, r ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun k => k - 100) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at hab; omega
          · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
            exact ⟨100 + i, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
          · intro k hk; simp only [Finset.mem_Ico] at hk
            rw [← pow_add, Nat.add_sub_cancel' hk.1]
        rw [hshift, geom_sum_eq (by linarith : r ≠ 1)] at h1
        have hfrac : (r ^ d - 1) / (r - 1) ≤ 1 / (1 - r) := by
          have heq : (r ^ d - 1) / (r - 1) = (1 - r ^ d) / (1 - r) := by
            have hne : 1 - r ≠ 0 := by linarith
            have hne' : r - 1 ≠ 0 := by linarith
            field_simp [hne, hne']; ring
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le d]) (by linarith)
        exact h1.trans (by
          calc r ^ 100 * ((r ^ d - 1) / (r - 1)) ≤ r ^ 100 * (1 / (1 - r)) :=
                mul_le_mul_of_nonneg_left hfrac (pow_nonneg hr_pos.le 100)
            _ = r ^ 100 / (1 - r) := by ring)
      have hr100 : r ^ 100 = 1 / (2 : ℝ) ^ 50 := by
        dsimp [r]; rw [inv_pow, one_div, inv_inj]
        rw [show (100 : ℕ) = 2 * 50 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
      have hfin : r ^ 100 / (1 - r) ≤ 4 / (2 : ℝ) ^ 50 := by
        rw [hr100]
        calc (1 / (2 : ℝ) ^ 50) / (1 - r) ≤ (1 / (2 : ℝ) ^ 50) / (1 / 4 : ℝ) :=
              div_le_div₀ (by positivity) le_rfl (by norm_num) (by linarith)
          _ = 4 / (2 : ℝ) ^ 50 := by ring
      exact (Finset.sum_le_sum hpt).trans (hgeom.trans hfin)
    have hnum : 300 / (20 : ℝ) ^ 16 + 4 / (2 : ℝ) ^ 50 ≤ 1 / (2 * (SCALE : ℝ)) := by
      unfold SCALE; norm_num
    rw [hK_split, Finset.sum_union hK_disj] at hgroup
    linarith only [hgroup, hlow, hhigh, hnum]
  exact (norm_sum_le _ _).trans (hbij.trans (by linarith only [hpair_split, hk2_bd, hk3_bd]))

/-- High-cutoff prime-power difference bound for `300 ≤ a - wLo`:
    avoids the `k ≥ 25` fixed floor in `higherPrimePowerFeeReal` and certifies the `k ≥ 3`
    prime-power tail is `< 1 / (2 * SCALE)`. -/
theorem norm_trapezoidPrimeSum_sub_psi_le_large {a b wLo wHi bCell : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo300 : 300 ≤ a - wLo) (hab : a ≤ b)
    {N : ℕ} (hN_pos : 0 < N) (hlogN : Real.log (N : ℝ) ≤ bCell)
    {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    let lo := a - wLo
    let hi := b + wHi
    ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ ≤
      bCell * (Real.exp (-lo / 2) / lo) +
      (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
            (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
      1 / (2 * (SCALE : ℝ)) := by
  intro lo hi
  set M : ℕ := Nat.floor (Real.exp hi)
  have hlo_pos : 0 < lo := by linarith
  have hhi_ge_lo : lo ≤ hi := by dsimp [lo, hi]; linarith
  let term : ℕ → ℂ := fun n =>
    (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) : ℝ) : ℂ) *
      ψ (n : ZMod f) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))
  have hprime_eq :
      trapezoidPrimeSum a b wLo wHi N ψ t =
      ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N), term p := by
    unfold trapezoidPrimeSum
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
    dsimp [term]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlog_ne, one_mul]
  have hdiff_eq :
      trapezoidPsiSum a b wLo wHi ψ t - trapezoidPrimeSum a b wLo wHi N ψ t =
      (∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p) +
      (∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n) := by
    rw [hprime_eq]; unfold trapezoidPsiSum
    change (∑ n ∈ Finset.Icc 2 M, term n) - ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N), term p = _
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 M) (fun n => n.Prime) term).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not ((Finset.Icc 2 M).filter Nat.Prime) (fun p => ¬ p ∣ N) term).symm
    have hf1 : ((Finset.Icc 2 M).filter Nat.Prime).filter (fun p => ¬ p ∣ N) =
        (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by ext p; simp [and_assoc]
    have hf2 : ((Finset.Icc 2 M).filter Nat.Prime).filter (fun p => ¬ ¬ p ∣ N) =
        (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N) := by ext p; simp [and_assoc]
    rw [hf1, hf2] at hsplit2; rw [hsplit1, hsplit2]; ring
  rw [norm_sub_rev, hdiff_eq]
  have hterm_norm : ∀ n : ℕ, 2 ≤ n →
      ‖term n‖ ≤ (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := fun n hn => by
    have hn_pos : 0 < n := by omega
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hfac_nn : 0 ≤ (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) :=
      mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le)
        (trapezoidWindow_nonneg _ _ _ _ _)
    dsimp [term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_nn,
      Complex.norm_natCast_cpow_of_pos hn_pos]
    have hre : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
    rw [hre]
    calc _ ≤ ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
                trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) * 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hfac_nn)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = _ := by ring
  -- Part 1: Omitted primes `p ∣ N`
  have homit : ‖∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p‖ ≤
      bCell * (Real.exp (-lo / 2) / lo) := by
    set S_om := (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N ∧ lo < Real.log (p : ℝ))
    have hsum_eq : ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p = ∑ p ∈ S_om, term p := by
      symm
      refine Finset.sum_subset (fun p hp => by
        simp only [S_om, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩) fun p hp hnot => ?_
      have hle : Real.log (p : ℝ) ≤ lo := by
        by_contra hgt
        exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
          (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2, not_le.mp hgt⟩)
      dsimp [term]; rw [trapezoidWindow_eq_zero_of_le hle]; simp
    rw [hsum_eq]
    have hprod_dvd : (∏ p ∈ S_om, p) ∣ N := by
      have haux : ∀ T : Finset ℕ, T ⊆ S_om → (∏ p ∈ T, p) ∣ N := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p T hpT ih =>
          rw [Finset.prod_insert hpT]
          have hpS := hT (Finset.mem_insert_self p T)
          have hT' : T ⊆ S_om := fun q hq => hT (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes (Finset.mem_filter.mp hpS).2.1
                (Finset.mem_filter.mp (hT' hq)).2.1).mpr (fun h => hpT (h ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd (Finset.mem_filter.mp hpS).2.2.1 (ih hT')
      exact haux S_om (Finset.Subset.refl _)
    have hcard_om : (S_om.card : ℝ) ≤ bCell / lo := by
      rw [le_div_iff₀ hlo_pos]
      have hprod_le : ((∏ p ∈ S_om, p : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hN_pos hprod_dvd
      have hexp_le : (Real.exp lo) ^ S_om.card ≤ ((∏ p ∈ S_om, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        have haux : ∀ T : Finset ℕ, (∀ p ∈ T, Real.exp lo ≤ (p : ℝ)) → (Real.exp lo) ^ T.card ≤ ∏ p ∈ T, (p : ℝ) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | @insert p T hpT ih =>
            intro hall
            rw [Finset.card_insert_of_notMem hpT, pow_succ', Finset.prod_insert hpT]
            exact mul_le_mul (hall p (Finset.mem_insert_self p T))
              (ih fun q hq => hall q (Finset.mem_insert_of_mem hq))
              (pow_nonneg (Real.exp_pos lo).le _) (Nat.cast_nonneg p)
        refine haux S_om fun p hp => ?_
        have hlt := (Finset.mem_filter.mp hp).2.2.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.1.pos
        have := Real.exp_le_exp.mpr hlt.le
        rwa [Real.exp_log hp_pos] at this
      have hlog := Real.log_le_log (pow_pos (Real.exp_pos lo) S_om.card) (hexp_le.trans hprod_le)
      rw [Real.log_pow, Real.log_exp] at hlog; linarith
    calc ‖∑ p ∈ S_om, term p‖ ≤ ∑ p ∈ S_om, ‖term p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S_om, Real.exp (-lo / 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := (Finset.mem_filter.mp hp).2.1
          have hlog_gt := (Finset.mem_filter.mp hp).2.2.2
          have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
          refine (hterm_norm p hp_pr.two_le).trans ?_
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlog_ne, one_mul]
          have hw1 := trapezoidWindow_le_one a b wLo wHi (Real.log (p : ℝ))
          have hp_rpow : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-lo / 2) := by
            rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hp_pr.pos)]
            exact Real.exp_le_exp.mpr (by linarith)
          exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _) hw1).trans hp_rpow
      _ = (S_om.card : ℝ) * Real.exp (-lo / 2) := by simp
      _ ≤ (bCell / lo) * Real.exp (-lo / 2) := mul_le_mul_of_nonneg_right hcard_om (Real.exp_pos _).le
      _ = bCell * (Real.exp (-lo / 2) / lo) := by ring
  have hpp := norm_trapezoid_primePowers_le_large (b := b) (wHi := wHi) hlo300 ψ t
  exact (norm_add_le _ _).trans (by linarith only [homit, hpp])

set_option maxHeartbeats 800000 in
/-- **First-Principles Soundness of `computeEnvAlpha1U` (`α = 1`, `r = 1/2`, `w = 2`, 64 bins)**
    under pure GRH (`CitedPremises.UpstreamGRHPremise`) for every coarse window with
    `30_100_000 ≤ firstU ≤ lastU` (`lo ≥ 300`) and `Real.log N ≤ cellB`. -/
theorem computeEnvAlpha1U_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {gs : CoarseSharedGrids} (hGrids : checkCoarseSharedGrids gs = true)
    {cellB firstU lastU N : ℕ}
    (hfirst300 : 30100000 ≤ firstU) (hle : firstU ≤ lastU)
    (hlast_ratio : lastU + 1000 ≤ 2 ^ 20 * (firstU - 1000))
    (hN_pos : 0 < N) (hlogN : Real.log (N : ℝ) ≤ (cellB : ℝ))
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (t : ℝ) :
    let res := computeEnvAlpha1U gs cellB firstU lastU
    let a : ℝ := (firstU : ℝ) / 100000
    let b : ℝ := (lastU : ℝ) / 100000
    let w : ℝ := 1 / 100
    0 ≤ res.1.mant ∧ 0 ≤ res.2.1.mant ∧ 0 ≤ res.2.2.mant ∧
    0 ≤ res.1.val ∧ 0 ≤ res.2.1.val ∧ 0 ≤ res.2.2.val ∧
    ‖trapezoidPrimeSum a b w w N ψ t‖ ≤
      res.1.val + res.2.1.val * Real.log (f : ℝ) + res.2.2.val * Real.log (4 + |t|) := by
  intro res a b w
  have hS := SCALE_real_pos
  have hS_posZ : (0 : ℤ) < SCALE := by unfold SCALE; decide
  have hGrids' := hGrids
  unfold checkCoarseSharedGrids at hGrids'
  simp only [Bool.and_eq_true, beq_iff_eq] at hGrids'
  have hgAlpha_eq : gs.gAlpha1Hi = computeGAlpha1Hi := hGrids'.1.1.1.2
  have hbins64_eq : gs.fixedZeroBins64 = computeFixedZeroBins64 := hGrids'.1.1.2
  set loU := firstU - 1000
  set hiU := lastU + 1000
  have hloU_ge : 30099000 ≤ loU := by omega
  have hloU_le_hiU : loU ≤ hiU := by omega
  have ha_ge : (301 : ℝ) ≤ a := by
    dsimp [a]
    have h1 : (30100000 : ℝ) ≤ (firstU : ℝ) := by exact_mod_cast hfirst300
    linarith
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)
  have hw_pos : (0 : ℝ) < w := by dsimp [w]; norm_num
  have hlo_eq : a - w = (loU : ℝ) / 100000 := by
    dsimp [a, w, loU]; rw [Nat.cast_sub (by omega : 1000 ≤ firstU)]; push_cast; ring
  have hhi_eq : b + w = (hiU : ℝ) / 100000 := by
    dsimp [b, w, hiU]; push_cast; ring
  have hlo300 : (300 : ℝ) ≤ a - w := by
    rw [hlo_eq]
    have h1 : (30099000 : ℝ) ≤ (loU : ℝ) := by exact_mod_cast hloU_ge
    linarith
  have hlo_pos : (0 : ℝ) < a - w := by linarith
  -- Match `zeroHi`, `firstHi`, `secondHi`
  set zeroHi := (logRatI hiU loU).hi
  set firstHi := (GridI.ofRatParts 200000 firstU).hi
  set j1 := ceilDiv (10000000 * SCALE) (loU : ℤ) + ceilDiv (10000000 * SCALE) (firstU : ℤ) +
            ceilDiv (10000000 * SCALE) (lastU : ℤ) + ceilDiv (10000000 * SCALE) (hiU : ℤ)
  set v1 := ceilDiv ((10000000 : ℤ) * ((firstU * firstU - loU * loU : ℕ) : ℤ) * SCALE) ((loU * firstU * firstU : ℕ) : ℤ)
  set v2 := ceilDiv ((10000000000 : ℤ) * ((lastU * lastU - firstU * firstU : ℕ) : ℤ) * SCALE) ((firstU * firstU * lastU * lastU : ℕ) : ℤ)
  set v3 := ceilDiv ((10000000 : ℤ) * ((hiU * hiU - lastU * lastU : ℕ) : ℤ) * SCALE) ((lastU * lastU * hiU : ℕ) : ℤ)
  set secondHi := j1 + v1 + v2 + v3
  have hzero_bd : Real.log ((b + w) / (a - w)) ≤ (zeroHi : ℝ) / (SCALE : ℝ) := by
    rw [hlo_eq, hhi_eq]
    have hdiv : ((hiU : ℝ) / 100000) / ((loU : ℝ) / 100000) = (hiU : ℝ) / (loU : ℝ) := by ring
    rw [hdiv]
    exact (logRatI_mem_of_le (by omega) hloU_le_hiU hlast_ratio).2
  have hwin_le_zero : windowIntegral a b w w ≤ (zeroHi : ℝ) / (SCALE : ℝ) :=
    (windowIntegral_le_log_ratio hw_pos hw_pos hlo_pos hab).trans hzero_bd
  have hzero_nn : (0 : ℤ) ≤ zeroHi :=
    nonneg_of_div_scale_nonneg ((windowIntegral_nonneg hw_pos hw_pos hlo_pos hab).trans hwin_le_zero)
  have hfirst_bd : 2 / a ≤ (firstHi : ℝ) / (SCALE : ℝ) := by
    have hmem := (GridI.ofRatParts_mem 200000 (den := firstU) (by omega)).2
    have hrew : 2 / a = ((200000 : ℤ) : ℝ) / (firstU : ℝ) := by
      dsimp [a]; push_cast; field_simp [(by exact_mod_cast (by omega : firstU ≠ 0) : (firstU : ℝ) ≠ 0)]; ring
    rwa [← hrew] at hmem
  have hfirst_nn : (0 : ℤ) ≤ firstHi := nonneg_of_div_scale_nonneg ((by positivity : (0 : ℝ) ≤ 2 / a).trans hfirst_bd)
  set lo := a - w
  set hi := b + w
  set jumps := (1 / lo + 1 / a) / w + (1 / b + 1 / hi) / w
  set variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / w + (1 / a ^ 2 - 1 / b ^ 2) + hi * (1 / b ^ 2 - 1 / hi ^ 2) / w
  have hsecond_bd : jumps + variation ≤ (secondHi : ℝ) / (SCALE : ℝ) := by
    have hloU_pos : (0 : ℝ) < (loU : ℝ) := by exact_mod_cast (by omega : 0 < loU)
    have hfU_pos : (0 : ℝ) < (firstU : ℝ) := by exact_mod_cast (by omega : 0 < firstU)
    have hlU_pos : (0 : ℝ) < (lastU : ℝ) := by exact_mod_cast (by omega : 0 < lastU)
    have hhiU_pos : (0 : ℝ) < (hiU : ℝ) := by exact_mod_cast (by omega : 0 < hiU)
    have hloU_posZ : (0 : ℤ) < (loU : ℤ) := by exact_mod_cast (by omega : 0 < loU)
    have hfU_posZ : (0 : ℤ) < (firstU : ℤ) := by exact_mod_cast (by omega : 0 < firstU)
    have hlU_posZ : (0 : ℤ) < (lastU : ℤ) := by exact_mod_cast (by omega : 0 < lastU)
    have hhiU_posZ : (0 : ℤ) < (hiU : ℤ) := by exact_mod_cast (by omega : 0 < hiU)
    have hj_lo : (1 / lo) / w ≤ (ceilDiv (10000000 * SCALE) (loU : ℤ) : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (10000000 * SCALE) hloU_posZ) hS.le
      have hrew : (1 / lo) / w = (((10000000 * SCALE : ℤ) : ℝ) / ((loU : ℤ) : ℝ)) / (SCALE : ℝ) := by
        rw [show lo = (loU : ℝ) / 100000 from hlo_eq]; dsimp [w]; push_cast; field_simp [hS.ne', hloU_pos.ne']; ring
      rwa [hrew]
    have hj_a : (1 / a) / w ≤ (ceilDiv (10000000 * SCALE) (firstU : ℤ) : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (10000000 * SCALE) hfU_posZ) hS.le
      have hrew : (1 / a) / w = (((10000000 * SCALE : ℤ) : ℝ) / ((firstU : ℤ) : ℝ)) / (SCALE : ℝ) := by
        dsimp [a, w]; push_cast; field_simp [hS.ne', hfU_pos.ne']; ring
      rwa [hrew]
    have hj_b : (1 / b) / w ≤ (ceilDiv (10000000 * SCALE) (lastU : ℤ) : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (10000000 * SCALE) hlU_posZ) hS.le
      have hrew : (1 / b) / w = (((10000000 * SCALE : ℤ) : ℝ) / ((lastU : ℤ) : ℝ)) / (SCALE : ℝ) := by
        dsimp [b, w]; push_cast; field_simp [hS.ne', hlU_pos.ne']; ring
      rwa [hrew]
    have hj_hi : (1 / hi) / w ≤ (ceilDiv (10000000 * SCALE) (hiU : ℤ) : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (10000000 * SCALE) hhiU_posZ) hS.le
      have hrew : (1 / hi) / w = (((10000000 * SCALE : ℤ) : ℝ) / ((hiU : ℤ) : ℝ)) / (SCALE : ℝ) := by
        rw [show hi = (hiU : ℝ) / 100000 from hhi_eq]; dsimp [w]; push_cast; field_simp [hS.ne', hhiU_pos.ne']; ring
      rwa [hrew]
    have hloU_p : 0 < loU := by omega
    have hfU_p : 0 < firstU := by omega
    have hlU_p : 0 < lastU := by omega
    have hhiU_p : 0 < hiU := by omega
    have hv1_bd : lo * (1 / lo ^ 2 - 1 / a ^ 2) / w ≤ (v1 : ℝ) / (SCALE : ℝ) := by
      have hd_pos : (0 : ℤ) < ((loU * firstU * firstU : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < loU * firstU * firstU)
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real ((10000000 : ℤ) * ((firstU * firstU - loU * loU : ℕ) : ℤ) * SCALE) hd_pos) hS.le
      have hsub1 : ((firstU * firstU - loU * loU : ℕ) : ℝ) = (firstU : ℝ) ^ 2 - (loU : ℝ) ^ 2 := by
        rw [Nat.cast_sub (Nat.mul_le_mul (by omega) (by omega))]; push_cast; ring
      have hrew : lo * (1 / lo ^ 2 - 1 / a ^ 2) / w =
          ((((10000000 : ℤ) * ((firstU * firstU - loU * loU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) /
            (((loU * firstU * firstU : ℕ) : ℤ) : ℝ)) / (SCALE : ℝ) := by
        have hden1 : (((loU * firstU * firstU : ℕ) : ℤ) : ℝ) = (loU : ℝ) * (firstU : ℝ) * (firstU : ℝ) := by
          push_cast; rfl
        have hnum1 : (((10000000 : ℤ) * ((firstU * firstU - loU * loU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) =
            (10000000 : ℝ) * ((firstU : ℝ) ^ 2 - (loU : ℝ) ^ 2) * (SCALE : ℝ) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hsub1]; norm_num only
        rw [show lo = (loU : ℝ) / 100000 from hlo_eq, hnum1, hden1]; dsimp [a, w]
        have halg : ∀ x y s : ℝ, x ≠ 0 → y ≠ 0 → s ≠ 0 →
            (x / 100000) * (1 / (x / 100000) ^ 2 - 1 / (y / 100000) ^ 2) / (1 / 100) =
            (10000000 * (y ^ 2 - x ^ 2) * s) / (x * y * y) / s := fun x y s hx hy hs => by
          field_simp [hx, hy, hs]; ring
        exact halg (loU : ℝ) (firstU : ℝ) (SCALE : ℝ) hloU_pos.ne' hfU_pos.ne' hS.ne'
      rwa [hrew]
    have hv2_bd : (1 / a ^ 2 - 1 / b ^ 2) ≤ (v2 : ℝ) / (SCALE : ℝ) := by
      have hd_pos : (0 : ℤ) < ((firstU * firstU * lastU * lastU : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < firstU * firstU * lastU * lastU)
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real ((10000000000 : ℤ) * ((lastU * lastU - firstU * firstU : ℕ) : ℤ) * SCALE) hd_pos) hS.le
      have hsub2 : ((lastU * lastU - firstU * firstU : ℕ) : ℝ) = (lastU : ℝ) ^ 2 - (firstU : ℝ) ^ 2 := by
        rw [Nat.cast_sub (Nat.mul_le_mul hle hle)]; push_cast; ring
      have hrew : (1 / a ^ 2 - 1 / b ^ 2) =
          ((((10000000000 : ℤ) * ((lastU * lastU - firstU * firstU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) /
            (((firstU * firstU * lastU * lastU : ℕ) : ℤ) : ℝ)) / (SCALE : ℝ) := by
        have hden2 : (((firstU * firstU * lastU * lastU : ℕ) : ℤ) : ℝ) =
            (firstU : ℝ) * (firstU : ℝ) * (lastU : ℝ) * (lastU : ℝ) := by
          push_cast; rfl
        have hnum2 : (((10000000000 : ℤ) * ((lastU * lastU - firstU * firstU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) =
            (10000000000 : ℝ) * ((lastU : ℝ) ^ 2 - (firstU : ℝ) ^ 2) * (SCALE : ℝ) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hsub2]; norm_num only
        rw [hnum2, hden2]; dsimp [a, b]
        have halg : ∀ x y s : ℝ, x ≠ 0 → y ≠ 0 → s ≠ 0 →
            (1 / (x / 100000) ^ 2 - 1 / (y / 100000) ^ 2) =
            (10000000000 * (y ^ 2 - x ^ 2) * s) / (x * x * y * y) / s := fun x y s hx hy hs => by
          field_simp [hx, hy, hs]; ring
        exact halg (firstU : ℝ) (lastU : ℝ) (SCALE : ℝ) hfU_pos.ne' hlU_pos.ne' hS.ne'
      rwa [hrew]
    have hv3_bd : hi * (1 / b ^ 2 - 1 / hi ^ 2) / w ≤ (v3 : ℝ) / (SCALE : ℝ) := by
      have hd_pos : (0 : ℤ) < ((lastU * lastU * hiU : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < lastU * lastU * hiU)
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real ((10000000 : ℤ) * ((hiU * hiU - lastU * lastU : ℕ) : ℤ) * SCALE) hd_pos) hS.le
      have hsub3 : ((hiU * hiU - lastU * lastU : ℕ) : ℝ) = (hiU : ℝ) ^ 2 - (lastU : ℝ) ^ 2 := by
        rw [Nat.cast_sub (Nat.mul_le_mul (by omega) (by omega))]; push_cast; ring
      have hrew : hi * (1 / b ^ 2 - 1 / hi ^ 2) / w =
          ((((10000000 : ℤ) * ((hiU * hiU - lastU * lastU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) /
            (((lastU * lastU * hiU : ℕ) : ℤ) : ℝ)) / (SCALE : ℝ) := by
        have hden3 : (((lastU * lastU * hiU : ℕ) : ℤ) : ℝ) = (lastU : ℝ) * (lastU : ℝ) * (hiU : ℝ) := by
          push_cast; rfl
        have hnum3 : (((10000000 : ℤ) * ((hiU * hiU - lastU * lastU : ℕ) : ℤ) * SCALE : ℤ) : ℝ) =
            (10000000 : ℝ) * ((hiU : ℝ) ^ 2 - (lastU : ℝ) ^ 2) * (SCALE : ℝ) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hsub3]; norm_num only
        rw [show hi = (hiU : ℝ) / 100000 from hhi_eq, hnum3, hden3]; dsimp [b, w]
        have halg : ∀ x y s : ℝ, x ≠ 0 → y ≠ 0 → s ≠ 0 →
            (y / 100000) * (1 / (x / 100000) ^ 2 - 1 / (y / 100000) ^ 2) / (1 / 100) =
            (10000000 * (y ^ 2 - x ^ 2) * s) / (x * x * y) / s := fun x y s hx hy hs => by
          field_simp [hx, hy, hs]; ring
        exact halg (lastU : ℝ) (hiU : ℝ) (SCALE : ℝ) hlU_pos.ne' hhiU_pos.ne' hS.ne'
      rwa [hrew]
    have hsplit_j : jumps = (1 / lo) / w + (1 / a) / w + (1 / b) / w + (1 / hi) / w := by dsimp [jumps]; ring
    have hcast_s : (secondHi : ℝ) / (SCALE : ℝ) =
        (ceilDiv (10000000 * SCALE) (loU : ℤ) : ℝ) / (SCALE : ℝ) +
        (ceilDiv (10000000 * SCALE) (firstU : ℤ) : ℝ) / (SCALE : ℝ) +
        (ceilDiv (10000000 * SCALE) (lastU : ℤ) : ℝ) / (SCALE : ℝ) +
        (ceilDiv (10000000 * SCALE) (hiU : ℤ) : ℝ) / (SCALE : ℝ) +
        (v1 : ℝ) / (SCALE : ℝ) + (v2 : ℝ) / (SCALE : ℝ) + (v3 : ℝ) / (SCALE : ℝ) := by
      dsimp [secondHi, j1]; push_cast; ring
    rw [hsplit_j, hcast_s]; dsimp [variation]; linarith
  have hsecond_nn : (0 : ℤ) ≤ secondHi := by
    have h1 : 0 ≤ jumps + variation := by
      dsimp [jumps, variation]
      have hlo_lt_a : lo ≤ a := by dsimp [lo, w]; linarith
      have hb_lt_hi : b ≤ hi := by dsimp [hi, w]; linarith
      have h1' : 0 ≤ 1 / lo ^ 2 - 1 / a ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hlo_pos) (sq_le_sq' (by linarith) hlo_lt_a))
      have h2' : 0 ≤ 1 / a ^ 2 - 1 / b ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos (by linarith)) (sq_le_sq' (by linarith) hab))
      have h3' : 0 ≤ 1 / b ^ 2 - 1 / hi ^ 2 := sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos (by linarith)) (sq_le_sq' (by linarith) hb_lt_hi))
      have h4' : 0 ≤ (1 / lo + 1 / a) / w + (1 / b + 1 / hi) / w := by positivity
      have h5' : 0 ≤ lo * (1 / lo ^ 2 - 1 / a ^ 2) / w := by positivity
      have h6' : 0 ≤ hi * (1 / b ^ 2 - 1 / hi ^ 2) / w := by positivity
      linarith
    exact nonneg_of_div_scale_nonneg (h1.trans hsecond_bd)
  -- Build the 64 real bins matching `computeFixedZeroBins64`!
  let binsR : List (ℝ × ℝ × ℝ × ℝ) := (List.range 64).map fun n =>
    (((1 + 4 * n : ℕ) : ℝ) / 2, ((5 + 4 * n : ℕ) : ℝ) / 2, (1 : ℝ), ((logRatI (5 + 4 * n) 2).hi : ℝ) / (SCALE : ℝ))
  have hbins_valid : ∀ b4 ∈ binsR,
      0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
      ValidZeroIntervalCoeff 1 (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2 := by
    intro b4 hb4
    rcases List.mem_map.mp hb4 with ⟨n, hn, rfl⟩
    have hn64 : n < 64 := List.mem_range.mp hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    refine ⟨by positivity, by push_cast; linarith, Or.inl ⟨?_, ?_⟩⟩
    · have hspan : ((5 + 4 * n : ℕ) : ℝ) / 2 - ((1 + 4 * n : ℕ) : ℝ) / 2 = 2 := by push_cast; ring
      rw [hspan]; norm_num
    · have hmem := (logRatI_mem_of_le (num := 5 + 4 * n) (den := 2) (by decide) (by omega) (by omega)).2
      have harg : 1 + (((1 + 4 * n : ℕ) : ℝ) / 2 + ((5 + 4 * n : ℕ) : ℝ) / 2) / 2 / 4 ≤ ((5 + 4 * n : ℕ) : ℝ) / 2 := by
        push_cast; linarith
      exact (Real.log_le_log (by positivity) harg).trans (by simpa using hmem)
  have hbins_cover : ∀ ξ : ℝ, (1 / 2 : ℝ) < ξ → ξ < (253 / 2 : ℝ) + 2 →
      ∃ b4 ∈ binsR, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1 := by
    intro ξ hloξ hhiξ
    set n := Nat.floor ((ξ - 1 / 2) / 2)
    have hn_lt : n < 64 := by
      have h1 : (ξ - 1 / 2) / 2 < 64 := by linarith
      have h2 : (n : ℝ) ≤ (ξ - 1 / 2) / 2 := Nat.floor_le (by linarith)
      exact_mod_cast (h2.trans_lt h1)
    refine ⟨(((1 + 4 * n : ℕ) : ℝ) / 2, ((5 + 4 * n : ℕ) : ℝ) / 2, 1, ((logRatI (5 + 4 * n) 2).hi : ℝ) / (SCALE : ℝ)),
      List.mem_map.mpr ⟨n, List.mem_range.mpr hn_lt, rfl⟩, ?_, ?_⟩
    · have h2 : (n : ℝ) ≤ (ξ - 1 / 2) / 2 := Nat.floor_le (by linarith)
      push_cast; linarith
    · have h3 : (ξ - 1 / 2) / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast; linarith
  -- Match the 64-bin foldl in `computeEnvAlpha1U` to the real sums `A` and `B`!
  set short0 := ceilDiv (zeroHi * 5) 8
  have hshort0_bd : windowIntegral a b w w * (((1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) / (2 * 1)) ≤ (short0 : ℝ) / (SCALE : ℝ) := by
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (zeroHi * 5) (by decide : (0 : ℤ) < 8)) hS.le
    have hrew : (((zeroHi * 5 : ℤ) : ℝ) / ((8 : ℤ) : ℝ)) / (SCALE : ℝ) = ((zeroHi : ℝ) / (SCALE : ℝ)) * (5 / 8) := by
      push_cast; ring
    have hfac : (((1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) / (2 * 1)) = 5 / 8 := by norm_num
    rw [hfac]
    exact (mul_le_mul_of_nonneg_right hwin_le_zero (by norm_num)).trans (hrew ▸ hcd)
  have hshort0_nn : (0 : ℤ) ≤ short0 := ceilDiv_nonneg_local (mul_nonneg hzero_nn (by decide)) (by decide)
  -- Fold invariant over any `ns : List ℕ` with elements `< 64`
  have hfold_gen : ∀ (ns : List ℕ), (∀ n ∈ ns, n < 64) → ∀ (acc1 acc2 : ℤ), 0 ≤ acc1 → 0 ≤ acc2 →
      let resF := (ns.map fun n => (1 + 4 * n, 2, (logRatI (5 + 4 * n) 2).hi)).foldl
        (fun (acc : ℤ × ℤ) (x : ℕ × ℕ × ℤ) =>
          let (p, q, lgHi) := x
          let e1 := ceilDiv (firstHi * (q : ℤ)) (p : ℤ)
          let e2 := ceilDiv (secondHi * ((q * q : ℕ) : ℤ)) ((p * p : ℕ) : ℤ)
          let m12 := if bleInt zeroHi e1 then zeroHi else e1
          let env := if bleInt m12 e2 then m12 else e2
          let wt := 2 * env
          (acc.1 + wt, acc.2 + ceilDiv (wt * lgHi) SCALE)) (acc1, acc2)
      0 ≤ resF.1 ∧ 0 ≤ resF.2 ∧
      (acc1 : ℝ) / (SCALE : ℝ) +
        ((ns.map fun n => (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w (((1 + 4 * n : ℕ) : ℝ) / 2)).sum) ≤
          (resF.1 : ℝ) / (SCALE : ℝ) ∧
      (acc2 : ℝ) / (SCALE : ℝ) +
        ((ns.map fun n => (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w (((1 + 4 * n : ℕ) : ℝ) / 2) *
            (((logRatI (5 + 4 * n) 2).hi : ℝ) / (SCALE : ℝ))).sum) ≤
          (resF.2 : ℝ) / (SCALE : ℝ) := by
    intro ns
    induction ns with
    | nil => intro _ acc1 acc2 ha1 ha2; simp [ha1, ha2]
    | cons n tl ih =>
      intro hns acc1 acc2 ha1 ha2
      have hn64 : n < 64 := hns n (List.mem_cons_self ..)
      have htl64 : ∀ m ∈ tl, m < 64 := fun m hm => hns m (List.mem_cons_of_mem _ hm)
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      set p := 1 + 4 * n
      set q := 2
      set lgHi := (logRatI (5 + 4 * n) 2).hi
      set e1 := ceilDiv (firstHi * (q : ℤ)) (p : ℤ)
      set e2 := ceilDiv (secondHi * ((q * q : ℕ) : ℤ)) ((p * p : ℕ) : ℤ)
      set m12 := if bleInt zeroHi e1 then zeroHi else e1
      set env := if bleInt m12 e2 then m12 else e2
      set wt := 2 * env
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (by omega : 0 < p)
      have hp2_pos : (0 : ℤ) < ((p * p : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < p * p)
      have he1_nn : 0 ≤ e1 := ceilDiv_nonneg_local (mul_nonneg hfirst_nn (by decide)) hp_pos
      have he2_nn : 0 ≤ e2 := ceilDiv_nonneg_local (mul_nonneg hsecond_nn (by decide)) hp2_pos
      have hm12_nn : 0 ≤ m12 := by
        dsimp [m12]; by_cases h : bleInt zeroHi e1 = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
        · exact hzero_nn
        · exact he1_nn
      have henv_nn : 0 ≤ env := by
        dsimp [env]; by_cases h : bleInt m12 e2 = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
        · exact hm12_nn
        · exact he2_nn
      have hwt_nn : 0 ≤ wt := by dsimp [wt]; omega
      have hlg_nn : (0 : ℤ) ≤ lgHi := by
        have hmem := (logRatI_mem_of_le (num := 5 + 4 * n) (den := 2) (by decide) (by omega) (by omega)).2
        have hpos : (0 : ℝ) ≤ Real.log (((5 + 4 * n : ℕ) : ℝ) / 2) :=
          Real.log_nonneg (by have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; push_cast; linarith)
        exact nonneg_of_div_scale_nonneg (hpos.trans (by simpa using hmem))
      have hrec := ih htl64 (acc1 + wt) (acc2 + ceilDiv (wt * lgHi) SCALE) (by omega)
        (add_nonneg ha2 (ceilDiv_nonneg_local (mul_nonneg hwt_nn hlg_nn) hS_posZ))
      -- Bound `trapezoidFourierEnvelope a b w w (p / 2) ≤ env / SCALE`!
      set ξ : ℝ := (p : ℝ) / 2
      have hξ_pos : 0 < ξ := by dsimp [ξ, p]; positivity
      have henv_bd : trapezoidFourierEnvelope a b w w ξ ≤ (env : ℝ) / (SCALE : ℝ) := by
        have hle_z : trapezoidFourierEnvelope a b w w ξ ≤ (zeroHi : ℝ) / (SCALE : ℝ) := by
          unfold trapezoidFourierEnvelope
          simp only [not_le.mpr hξ_pos, ↓reduceIte]
          exact (min_le_left _ _).trans ((min_le_left _ _).trans hwin_le_zero)
        have hle_e1 : trapezoidFourierEnvelope a b w w ξ ≤ (e1 : ℝ) / (SCALE : ℝ) := by
          unfold trapezoidFourierEnvelope
          simp only [not_le.mpr hξ_pos, ↓reduceIte]
          have h1 : (2 / a) / ξ ≤ (e1 : ℝ) / (SCALE : ℝ) := by
            have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (firstHi * (q : ℤ)) hp_pos) hS.le
            have hrew : ((firstHi : ℝ) / (SCALE : ℝ)) / ξ = (((firstHi * (q : ℤ) : ℤ) : ℝ) / ((p : ℤ) : ℝ)) / (SCALE : ℝ) := by
              dsimp [ξ, q]; push_cast; field_simp [hS.ne', (show (p : ℝ) ≠ 0 by exact_mod_cast (by omega : p ≠ 0))]
            exact (div_le_div_of_nonneg_right hfirst_bd hξ_pos.le).trans (hrew.le.trans hcd)
          exact (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans h1))
        have hle_e2 : trapezoidFourierEnvelope a b w w ξ ≤ (e2 : ℝ) / (SCALE : ℝ) := by
          unfold trapezoidFourierEnvelope
          simp only [not_le.mpr hξ_pos, ↓reduceIte]
          have h1 : (jumps + variation) / ξ ^ 2 ≤ (e2 : ℝ) / (SCALE : ℝ) := by
            have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (secondHi * ((q * q : ℕ) : ℤ)) hp2_pos) hS.le
            have hrew : ((secondHi : ℝ) / (SCALE : ℝ)) / ξ ^ 2 =
                (((secondHi * ((q * q : ℕ) : ℤ) : ℤ) : ℝ) / (((p * p : ℕ) : ℤ) : ℝ)) / (SCALE : ℝ) := by
              dsimp [ξ, q]; push_cast; field_simp [hS.ne', (show (p : ℝ) ≠ 0 by exact_mod_cast (by omega : p ≠ 0))]; ring
            exact (div_le_div_of_nonneg_right hsecond_bd (sq_nonneg ξ)).trans (hrew.le.trans hcd)
          exact (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans h1))
        dsimp [env, m12]
        by_cases h1 : bleInt zeroHi e1 = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte]
        · by_cases h2 : bleInt zeroHi e2 = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte]
          · exact hle_z
          · exact hle_e2
        · by_cases h2 : bleInt e1 e2 = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte]
          · exact hle_e1
          · exact hle_e2
      have hwt_bd : (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w ξ ≤ (wt : ℝ) / (SCALE : ℝ) := by
        dsimp [wt]; push_cast; rw [mul_div_assoc]; linarith only [henv_bd]
      have hwt_lg_bd : (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w ξ * ((lgHi : ℝ) / (SCALE : ℝ)) ≤
          (ceilDiv (wt * lgHi) SCALE : ℝ) / (SCALE : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hwt_bd (div_nonneg (by exact_mod_cast hlg_nn : (0 : ℝ) ≤ (lgHi : ℝ)) hS.le)
        have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (wt * lgHi) hS_posZ) hS.le
        have hrew : ((wt : ℝ) / (SCALE : ℝ)) * ((lgHi : ℝ) / (SCALE : ℝ)) =
            (((wt * lgHi : ℤ) : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) := by push_cast; ring
        exact h1.trans (hrew.le.trans hcd)
      refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
      · have hcast1 : ((acc1 + wt : ℤ) : ℝ) / (SCALE : ℝ) = (acc1 : ℝ) / (SCALE : ℝ) + (wt : ℝ) / (SCALE : ℝ) := by push_cast; ring
        linarith [hrec.2.2.1]
      · have hcast2 : ((acc2 + ceilDiv (wt * lgHi) SCALE : ℤ) : ℝ) / (SCALE : ℝ) =
            (acc2 : ℝ) / (SCALE : ℝ) + (ceilDiv (wt * lgHi) SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
        linarith [hrec.2.2.2]
  have hfold64 := hfold_gen (List.range 64) (fun n hn => List.mem_range.mp hn) short0 0 hshort0_nn le_rfl
  set foldPair := gs.fixedZeroBins64.foldl (fun (acc : ℤ × ℤ) (x : ℕ × ℕ × ℤ) =>
    let (p, q, lgHi) := x
    let e1 := ceilDiv (firstHi * (q : ℤ)) (p : ℤ)
    let e2 := ceilDiv (secondHi * ((q * q : ℕ) : ℤ)) ((p * p : ℕ) : ℤ)
    let m12 := if bleInt zeroHi e1 then zeroHi else e1
    let env := if bleInt m12 e2 then m12 else e2
    let wt := 2 * env
    (acc.1 + wt, acc.2 + ceilDiv (wt * lgHi) SCALE)) (short0, 0)
  have hfold_eq : foldPair = ((List.range 64).map fun n => (1 + 4 * n, 2, (logRatI (5 + 4 * n) 2).hi)).foldl
      (fun (acc : ℤ × ℤ) (x : ℕ × ℕ × ℤ) =>
        let (p, q, lgHi) := x
        let e1 := ceilDiv (firstHi * (q : ℤ)) (p : ℤ)
        let e2 := ceilDiv (secondHi * ((q * q : ℕ) : ℤ)) ((p * p : ℕ) : ℤ)
        let m12 := if bleInt zeroHi e1 then zeroHi else e1
        let env := if bleInt m12 e2 then m12 else e2
        let wt := 2 * env
        (acc.1 + wt, acc.2 + ceilDiv (wt * lgHi) SCALE)) (short0, 0) := by
    dsimp [foldPair]; rw [hbins64_eq]; rfl
  -- Now match `shortHi` and `longHi` with `A` and `B` of `trapezoidZeroSum_le_of_binPartition`!
  set shortHi := foldPair.1 + ceilDiv (secondHi * 2) 253
  set lgEndHi := (logRatI 253 2).hi
  set tailLFactor := ceilDiv (2 * (lgEndHi + SCALE)) 253 + (GridI.ofRatParts 4 64009).hi
  set longHi := foldPair.2 + ceilDiv (secondHi * tailLFactor) SCALE
  set trivHi := ceilDiv zeroHi (SCALE - 1) + 1
  set powHi := ceilDiv (zeroHi + 1) 2 + 2
  set constHi := ceilDiv (gs.gAlpha1Hi * shortHi) SCALE + longHi + trivHi + powHi + (cellB : ℤ)
  set slopeHi := shortHi + 1
  have hshortHi_nn : 0 ≤ shortHi := add_nonneg (hfold_eq ▸ hfold64.1) (ceilDiv_nonneg_local (mul_nonneg hsecond_nn (by decide)) (by decide))
  have hlgEnd_bd : Real.log (253 / 2 : ℝ) ≤ (lgEndHi : ℝ) / (SCALE : ℝ) := by
    simpa using (logRatI_mem_of_le (num := 253) (den := 2) (by decide) (by decide) (by decide)).2
  have hlgEnd_nn : (0 : ℤ) ≤ lgEndHi :=
    nonneg_of_div_scale_nonneg ((Real.log_nonneg (by norm_num)).trans hlgEnd_bd)
  have htailL_bd : (Real.log (253 / 2 : ℝ) + 1) / (253 / 2 : ℝ) + (1 + 2 / 2) / (2 * (253 / 2 : ℝ) ^ 2) ≤
      (tailLFactor : ℝ) / (SCALE : ℝ) := by
    have h1 : (Real.log (253 / 2 : ℝ) + 1) / (253 / 2 : ℝ) ≤ (ceilDiv (2 * (lgEndHi + SCALE)) 253 : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (2 * (lgEndHi + SCALE)) (by decide : (0 : ℤ) < 253)) hS.le
      have hrew : (((2 * (lgEndHi + SCALE) : ℤ) : ℝ) / ((253 : ℤ) : ℝ)) / (SCALE : ℝ) =
          (((lgEndHi : ℝ) / (SCALE : ℝ)) + 1) / (253 / 2 : ℝ) := by
        push_cast; field_simp [hS.ne']
      rw [hrew] at hcd
      exact (div_le_div_of_nonneg_right (by linarith) (by norm_num)).trans hcd
    have h2 : (1 + 2 / 2 : ℝ) / (2 * (253 / 2 : ℝ) ^ 2) ≤ ((GridI.ofRatParts 4 64009).hi : ℝ) / (SCALE : ℝ) := by
      have hmem := (GridI.ofRatParts_mem 4 (den := 64009) (by decide)).2
      have hrew : (1 + 2 / 2 : ℝ) / (2 * (253 / 2 : ℝ) ^ 2) = ((4 : ℤ) : ℝ) / ((64009 : ℕ) : ℝ) := by norm_num
      rwa [hrew]
    have hcast : (tailLFactor : ℝ) / (SCALE : ℝ) =
        (ceilDiv (2 * (lgEndHi + SCALE)) 253 : ℝ) / (SCALE : ℝ) + ((GridI.ofRatParts 4 64009).hi : ℝ) / (SCALE : ℝ) := by
      dsimp [tailLFactor]; push_cast; ring
    linarith
  have htailL_nn : (0 : ℤ) ≤ tailLFactor :=
    nonneg_of_div_scale_nonneg ((add_nonneg (div_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one) (by norm_num)) (by positivity)).trans htailL_bd)
  have hlongHi_nn : 0 ≤ longHi := add_nonneg (hfold_eq ▸ hfold64.2.1)
    (ceilDiv_nonneg_local (mul_nonneg hsecond_nn htailL_nn) hS_posZ)
  have htriv_nn : 0 ≤ trivHi := add_nonneg (ceilDiv_nonneg_local hzero_nn (by unfold SCALE; decide)) (by decide)
  have hpow_nn : 0 ≤ powHi := add_nonneg (ceilDiv_nonneg_local (by omega) (by decide)) (by decide)
  have hgAlpha_bd : clampedGAlpha 1 ≤ (gs.gAlpha1Hi : ℝ) / (SCALE : ℝ) := by
    rw [hgAlpha_eq]; exact computeGAlpha1Hi_sound
  have hgAlpha_nn : (0 : ℤ) ≤ gs.gAlpha1Hi := nonneg_of_div_scale_nonneg ((clampedGAlpha_nonneg 1).trans hgAlpha_bd)
  have hconstHi_nn : 0 ≤ constHi := by
    have h1 : 0 ≤ ceilDiv (gs.gAlpha1Hi * shortHi) SCALE := ceilDiv_nonneg_local (mul_nonneg hgAlpha_nn hshortHi_nn) hS_posZ
    dsimp [constHi]; omega
  have hslopeHi_nn : 0 ≤ slopeHi := by dsimp [slopeHi]; omega
  -- Apply `norm_trapezoidPsiSum_le_of_grh` + `trapezoidZeroSum_le_of_binPartition`!
  have hpsi_bd : ‖trapezoidPsiSum a b w w ψ t‖ ≤
      ((shortHi : ℝ) / (SCALE : ℝ)) * (Real.log (f : ℝ) + clampedGAlpha 1 + Real.log (4 + |t|)) +
      (longHi : ℝ) / (SCALE : ℝ) +
      windowIntegral a b w w * (Real.exp (-(a - w) / 2) / (1 - Real.exp (-2 * (a - w)))) := by
    refine norm_trapezoidPsiSum_le_of_grh hGRH hw_pos hw_pos hlo_pos hab ψ hprim hψ t _ fun S hS_z => ?_
    have hz := trapezoidZeroSum_le_of_binPartition hGRH ψ hprim hψ hw_pos hw_pos hlo_pos hab
      (α := 1) (r := 1 / 2) (E := 253 / 2) (w := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      binsR hbins_valid hbins_cover t S hS_z
    refine hz.trans ?_
    have hL_nn : 0 ≤ Real.log (f : ℝ) + clampedGAlpha 1 + Real.log (4 + |t|) :=
      add_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))) (clampedGAlpha_nonneg 1))
        (Real.log_nonneg (by linarith [abs_nonneg t]))
    have hA_le :
        windowIntegral a b w w * (((1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) / (2 * 1)) +
        (binsR.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b w w b4.1).sum +
        (2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation)) / (253 / 2 : ℝ) ≤
          (shortHi : ℝ) / (SCALE : ℝ) := by
      have hmap1 : (binsR.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b w w b4.1) =
          (List.range 64).map fun n => (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w (((1 + 4 * n : ℕ) : ℝ) / 2) := by
        simp [binsR, List.map_map]
      have htail1 : (2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation)) / (253 / 2 : ℝ) ≤
          (ceilDiv (secondHi * 2) 253 : ℝ) / (SCALE : ℝ) := by
        have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (secondHi * 2) (by decide : (0 : ℤ) < 253)) hS.le
        have hrew : (2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation)) / (253 / 2 : ℝ) =
            (jumps + variation) * 2 / 253 := by ring
        have hrew2 : (((secondHi * 2 : ℤ) : ℝ) / ((253 : ℤ) : ℝ)) / (SCALE : ℝ) =
            ((secondHi : ℝ) / (SCALE : ℝ)) * 2 / 253 := by push_cast; ring
        rw [hrew]; rw [hrew2] at hcd
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsecond_bd (by norm_num)) (by norm_num)).trans hcd
      have hcast : (shortHi : ℝ) / (SCALE : ℝ) = (foldPair.1 : ℝ) / (SCALE : ℝ) + (ceilDiv (secondHi * 2) 253 : ℝ) / (SCALE : ℝ) := by
        dsimp [shortHi]; push_cast; ring
      have hf1 := hfold64.2.2.1; rw [← hfold_eq] at hf1
      rw [hmap1, hcast]; linarith
    have hB_le :
        (binsR.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b w w b4.1 * b4.2.2.2).sum +
        (2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation)) *
          ((Real.log (253 / 2 : ℝ) + 1) / (253 / 2 : ℝ) + (1 + 2 / 2) / (2 * (253 / 2 : ℝ) ^ 2)) ≤
          (longHi : ℝ) / (SCALE : ℝ) := by
      have hmap2 : (binsR.map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b w w b4.1 * b4.2.2.2) =
          (List.range 64).map fun n => (2 * (1 : ℝ)) * trapezoidFourierEnvelope a b w w (((1 + 4 * n : ℕ) : ℝ) / 2) *
            (((logRatI (5 + 4 * n) 2).hi : ℝ) / (SCALE : ℝ)) := by
        simp [binsR, List.map_map]
      have htail2 : (2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation)) *
          ((Real.log (253 / 2 : ℝ) + 1) / (253 / 2 : ℝ) + (1 + 2 / 2) / (2 * (253 / 2 : ℝ) ^ 2)) ≤
          (ceilDiv (secondHi * tailLFactor) SCALE : ℝ) / (SCALE : ℝ) := by
        have h1 : 2 * (((1 : ℝ) ^ 2 + (2 / 2 : ℝ) ^ 2) / (2 * 1)) / 2 * (jumps + variation) = jumps + variation := by ring
        rw [h1]
        have hmul := mul_le_mul hsecond_bd htailL_bd
          (add_nonneg (div_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one) (by norm_num)) (by positivity))
          (div_nonneg (by exact_mod_cast hsecond_nn) hS.le)
        have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (secondHi * tailLFactor) hS_posZ) hS.le
        have hrew : ((secondHi : ℝ) / (SCALE : ℝ)) * ((tailLFactor : ℝ) / (SCALE : ℝ)) =
            (((secondHi * tailLFactor : ℤ) : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) := by push_cast; ring
        exact hmul.trans (hrew.le.trans hcd)
      have hcast : (longHi : ℝ) / (SCALE : ℝ) = (foldPair.2 : ℝ) / (SCALE : ℝ) + (ceilDiv (secondHi * tailLFactor) SCALE : ℝ) / (SCALE : ℝ) := by
        dsimp [longHi]; push_cast; ring
      have hf2 := hfold64.2.2.2; rw [← hfold_eq] at hf2
      simp only [Int.cast_zero, zero_div, zero_add] at hf2
      rw [hmap2, hcast]; linarith
    exact add_le_add (mul_le_mul_of_nonneg_right hA_le hL_nn) hB_le
  -- Bound trivial-zero term by `trivHi / SCALE`, omitted + prime powers by `(powHi + cellB) / SCALE`!
  have htriv_bd : windowIntegral a b w w * (Real.exp (-(a - w) / 2) / (1 - Real.exp (-2 * (a - w)))) ≤
      (trivHi : ℝ) / (SCALE : ℝ) := by
    have he1 : Real.exp (-(a - w) / 2) ≤ 1 / (20 : ℝ) ^ 10 := by
      have : -(a - w) / 2 = -(lo / 2) := by dsimp [lo]; ring
      rw [this]; exact exp_neg_le_of_ge_30 (by linarith only [hlo300])
    have he2 : Real.exp (-2 * (a - w)) ≤ 1 / (20 : ℝ) ^ 10 := by
      have : -2 * (a - w) = -(2 * lo) := by dsimp [lo]; ring
      rw [this]; exact exp_neg_le_of_ge_30 (by linarith only [hlo300])
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-2 * (a - w)) := by
      have h20 : (1 / (20 : ℝ) ^ 10) ≤ 1 / 2 := by norm_num
      linarith only [he2, h20]
    have hfrac : Real.exp (-(a - w) / 2) / (1 - Real.exp (-2 * (a - w))) ≤ 1 / ((SCALE : ℝ) - 1) := by
      have h1 : Real.exp (-(a - w) / 2) / (1 - Real.exp (-2 * (a - w))) ≤ 2 / (20 : ℝ) ^ 10 := by
        calc _ ≤ (1 / (20 : ℝ) ^ 10) / (1 / 2 : ℝ) := div_le_div₀ (by norm_num) he1 (by norm_num) hden_ge
          _ = 2 / (20 : ℝ) ^ 10 := by ring
      have h2 : 2 / (20 : ℝ) ^ 10 ≤ 1 / ((SCALE : ℝ) - 1) := by unfold SCALE; norm_num
      exact h1.trans h2
    have hSm1_posZ : (0 : ℤ) < SCALE - 1 := by unfold SCALE; decide
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real zeroHi hSm1_posZ) hS.le
    have hrew : ((zeroHi : ℝ) / (SCALE : ℝ)) * (1 / ((SCALE : ℝ) - 1)) =
        ((zeroHi : ℝ) / ((SCALE - 1 : ℤ) : ℝ)) / (SCALE : ℝ) := by push_cast; ring
    have hcast : (trivHi : ℝ) / (SCALE : ℝ) = (ceilDiv zeroHi (SCALE - 1) : ℝ) / (SCALE : ℝ) + 1 / (SCALE : ℝ) := by
      dsimp [trivHi]; push_cast; ring
    have hmul := mul_le_mul hwin_le_zero hfrac (div_nonneg (Real.exp_pos _).le (by linarith only [hden_ge]))
      (div_nonneg (by exact_mod_cast hzero_nn : (0 : ℝ) ≤ (zeroHi : ℝ)) hS.le)
    rw [hrew] at hmul; rw [hcast]; linarith only [hmul, hcd, div_nonneg zero_le_one hS.le]
  have hsub_bd := norm_trapezoidPrimeSum_sub_psi_le_large hw_pos hw_pos hlo300 hab hN_pos hlogN ψ t
  have homit_bd : (cellB : ℝ) * (Real.exp (-(a - w) / 2) / (a - w)) ≤ (cellB : ℝ) / (SCALE : ℝ) := by
    have he1 : Real.exp (-(a - w) / 2) ≤ 1 / (20 : ℝ) ^ 10 := by
      have : -(a - w) / 2 = -(lo / 2) := by dsimp [lo]; ring
      rw [this]; exact exp_neg_le_of_ge_30 (by linarith only [hlo300])
    have hfrac : Real.exp (-(a - w) / 2) / (a - w) ≤ 1 / (SCALE : ℝ) := by
      have h1 : (1 / (20 : ℝ) ^ 10) / 300 ≤ 1 / (SCALE : ℝ) := by unfold SCALE; norm_num
      exact (div_le_div₀ (by norm_num) he1 (by norm_num) hlo300).trans h1
    calc (cellB : ℝ) * (Real.exp (-(a - w) / 2) / (a - w))
        ≤ (cellB : ℝ) * (1 / (SCALE : ℝ)) := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
      _ = (cellB : ℝ) / (SCALE : ℝ) := by ring
  have hsq_bd :
      (1 / 2 : ℝ) * (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp ((b + w) / 2)))).filter
          (fun p : ℕ => p.Prime ∧ (a - w) / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
        1 / (2 * (SCALE : ℝ)) ≤ (powHi : ℝ) / (SCALE : ℝ) := by
    have hfilt_eq :
        (Finset.Icc 2 (Nat.floor (Real.exp ((b + w) / 2)))).filter
          (fun p : ℕ => p.Prime ∧ (a - w) / 2 ≤ Real.log (p : ℝ)) =
        (Finset.Icc 2 (Nat.floor (Real.exp ((b + w) / 2)))).filter
          (fun p : ℕ => p.Prime ∧ Real.exp ((a - w) / 2) ≤ (p : ℝ)) := by
      ext p; simp only [Finset.mem_filter]
      exact and_congr_right fun _ => and_congr_right fun hp => Real.le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)
    rw [hfilt_eq]
    have hsp := sum_inv_primes_Icc_le_log_add_inv_scale hGRH (u := lo / 2) (v := hi / 2)
      (by linarith only [hlo300]) (by dsimp [lo, hi]; linarith only [hab, hw_pos])
    have hdiv2 : (hi / 2) / (lo / 2) = hi / lo := by ring
    rw [hdiv2] at hsp
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (zeroHi + 1) (by decide : (0 : ℤ) < 2)) hS.le
    have hrew : ((zeroHi + 1 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) / (SCALE : ℝ) = (1 / 2 : ℝ) * ((zeroHi : ℝ) / (SCALE : ℝ) + 1 / (SCALE : ℝ)) := by
      push_cast; ring
    have hcast : (powHi : ℝ) / (SCALE : ℝ) = (ceilDiv (zeroHi + 1) 2 : ℝ) / (SCALE : ℝ) + 2 / (SCALE : ℝ) := by
      dsimp [powHi]; push_cast; ring
    have h12 : 1 / (2 * (SCALE : ℝ)) ≤ 2 / (SCALE : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hS]; linarith only [hS]
    rw [hrew] at hcd; rw [hcast]; exact by
      change (1 / 2 : ℝ) * (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (lo / 2) ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)) + 1 / (2 * (SCALE : ℝ)) ≤ _
      linarith only [hsp, hzero_bd, hcd, h12]
  have hshort_nnR : (0 : ℝ) ≤ (shortHi : ℝ) := by exact_mod_cast hshortHi_nn
  have hconst_nnR : (0 : ℝ) ≤ (constHi : ℝ) := by exact_mod_cast hconstHi_nn
  have hslope_nnR : (0 : ℝ) ≤ (slopeHi : ℝ) := by exact_mod_cast hslopeHi_nn
  have hg_mul_bd : ((shortHi : ℝ) / (SCALE : ℝ)) * clampedGAlpha 1 ≤
      (ceilDiv (gs.gAlpha1Hi * shortHi) SCALE : ℝ) / (SCALE : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hgAlpha_bd (div_nonneg hshort_nnR hS.le)
    have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (gs.gAlpha1Hi * shortHi) hS_posZ) hS.le
    have hrew : ((shortHi : ℝ) / (SCALE : ℝ)) * ((gs.gAlpha1Hi : ℝ) / (SCALE : ℝ)) =
        (((gs.gAlpha1Hi * shortHi : ℤ) : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) := by push_cast; ring
    exact h1.trans (hrew.le.trans hcd)
  have hres_eq : res = (SciHi.normPos constHi (-10), SciHi.normPos slopeHi (-10), SciHi.normPos shortHi (-10)) := rfl
  have hpow10 : (10 : ℝ) ^ (-10 : ℤ) = (SCALE : ℝ)⁻¹ := by unfold SCALE; norm_num
  have hdiv10 : ∀ z : ℤ, (z : ℝ) / (SCALE : ℝ) ≤ (z : ℝ) * (10 : ℝ) ^ (-10 : ℤ) := fun z => by
    rw [hpow10, ← div_eq_mul_inv]
  have hc_mem := SciHi.normPos_mem (div_nonneg hconst_nnR hS.le) constHi (-10) (hdiv10 constHi)
  have hs_mem := SciHi.normPos_mem (div_nonneg hslope_nnR hS.le) slopeHi (-10) (hdiv10 slopeHi)
  have hf_mem := SciHi.normPos_mem (div_nonneg hshort_nnR hS.le) shortHi (-10) (hdiv10 shortHi)
  have hc_val_nn : 0 ≤ (SciHi.normPos constHi (-10)).val := (div_nonneg hconst_nnR hS.le).trans hc_mem.2
  have hs_val_nn : 0 ≤ (SciHi.normPos slopeHi (-10)).val := (div_nonneg hslope_nnR hS.le).trans hs_mem.2
  have hf_val_nn : 0 ≤ (SciHi.normPos shortHi (-10)).val := (div_nonneg hshort_nnR hS.le).trans hf_mem.2
  rw [hres_eq]
  dsimp only
  refine ⟨hc_mem.1, hs_mem.1, hf_mem.1, hc_val_nn, hs_val_nn, hf_val_nn, ?_⟩
  have htri : ‖trapezoidPrimeSum a b w w N ψ t‖ ≤
      ‖trapezoidPsiSum a b w w ψ t‖ + ‖trapezoidPrimeSum a b w w N ψ t - trapezoidPsiSum a b w w ψ t‖ := by
    have h := norm_add_le (trapezoidPsiSum a b w w ψ t) (trapezoidPrimeSum a b w w N ψ t - trapezoidPsiSum a b w w ψ t)
    simpa [add_sub_cancel] using h
  have hconst_cast : (constHi : ℝ) / (SCALE : ℝ) =
      (ceilDiv (gs.gAlpha1Hi * shortHi) SCALE : ℝ) / (SCALE : ℝ) +
      (longHi : ℝ) / (SCALE : ℝ) + (trivHi : ℝ) / (SCALE : ℝ) +
      (powHi : ℝ) / (SCALE : ℝ) + (cellB : ℝ) / (SCALE : ℝ) := by
    have hdef : constHi = ceilDiv (gs.gAlpha1Hi * shortHi) SCALE + longHi + trivHi + powHi + (cellB : ℤ) := rfl
    rw [hdef]; push_cast; ring
  have hslope_ge : (shortHi : ℝ) / (SCALE : ℝ) ≤ (slopeHi : ℝ) / (SCALE : ℝ) := by
    have hdef : slopeHi = shortHi + 1 := rfl
    rw [hdef]; push_cast; exact div_le_div_of_nonneg_right (by linarith) hS.le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hlogt_nn : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hterm_f : ((shortHi : ℝ) / (SCALE : ℝ)) * Real.log (f : ℝ) ≤ (SciHi.normPos slopeHi (-10)).val * Real.log (f : ℝ) :=
    mul_le_mul_of_nonneg_right (hslope_ge.trans hs_mem.2) hlogf_nn
  have hterm_t : ((shortHi : ℝ) / (SCALE : ℝ)) * Real.log (4 + |t|) ≤ (SciHi.normPos shortHi (-10)).val * Real.log (4 + |t|) :=
    mul_le_mul_of_nonneg_right hf_mem.2 hlogt_nn
  have hconst_le : (constHi : ℝ) / (SCALE : ℝ) ≤ (SciHi.normPos constHi (-10)).val := hc_mem.2
  calc ‖trapezoidPrimeSum a b w w N ψ t‖
      ≤ ‖trapezoidPsiSum a b w w ψ t‖ + ‖trapezoidPrimeSum a b w w N ψ t - trapezoidPsiSum a b w w ψ t‖ := htri
    _ ≤ ((shortHi : ℝ) / (SCALE : ℝ) * (clampedGAlpha 1 + Real.log (f : ℝ) + Real.log (4 + |t|)) +
          (longHi : ℝ) / (SCALE : ℝ) + (trivHi : ℝ) / (SCALE : ℝ)) +
        ((cellB : ℝ) / (SCALE : ℝ) + (powHi : ℝ) / (SCALE : ℝ)) := by
          have h1 : ‖trapezoidPsiSum a b w w ψ t‖ ≤
              (shortHi : ℝ) / (SCALE : ℝ) * (clampedGAlpha 1 + Real.log (f : ℝ) + Real.log (4 + |t|)) +
              (longHi : ℝ) / (SCALE : ℝ) + (trivHi : ℝ) / (SCALE : ℝ) := by
            linarith only [hpsi_bd, htriv_bd]
          have h2 : ‖trapezoidPrimeSum a b w w N ψ t - trapezoidPsiSum a b w w ψ t‖ ≤
              (cellB : ℝ) / (SCALE : ℝ) + (powHi : ℝ) / (SCALE : ℝ) := by
            linarith only [hsub_bd, homit_bd, hsq_bd]
          exact add_le_add h1 h2
    _ = ((shortHi : ℝ) / (SCALE : ℝ) * clampedGAlpha 1 + (longHi : ℝ) / (SCALE : ℝ) +
          (trivHi : ℝ) / (SCALE : ℝ) + (powHi : ℝ) / (SCALE : ℝ) + (cellB : ℝ) / (SCALE : ℝ)) +
        ((shortHi : ℝ) / (SCALE : ℝ)) * Real.log (f : ℝ) +
        ((shortHi : ℝ) / (SCALE : ℝ)) * Real.log (4 + |t|) := by ring
    _ ≤ (constHi : ℝ) / (SCALE : ℝ) +
        (SciHi.normPos slopeHi (-10)).val * Real.log (f : ℝ) +
        (SciHi.normPos shortHi (-10)).val * Real.log (4 + |t|) := by
          have h0 : (shortHi : ℝ) / (SCALE : ℝ) * clampedGAlpha 1 + (longHi : ℝ) / (SCALE : ℝ) +
              (trivHi : ℝ) / (SCALE : ℝ) + (powHi : ℝ) / (SCALE : ℝ) + (cellB : ℝ) / (SCALE : ℝ) ≤
              (constHi : ℝ) / (SCALE : ℝ) := by rw [hconst_cast]; linarith only [hg_mul_bd]
          linarith only [h0, hterm_f, hterm_t]
    _ ≤ (SciHi.normPos constHi (-10)).val +
        (SciHi.normPos slopeHi (-10)).val * Real.log (f : ℝ) +
        (SciHi.normPos shortHi (-10)).val * Real.log (4 + |t|) := by
          linarith only [hconst_le]

/-- Extracts `e = envTab.get idx` soundness from `checkCoarseEnvList gs envTab 0 envs = true`
    when `envTab.size = envs.length` and `envTab.get idx = some e`! -/
theorem checkCoarseEnvList_mem_of_get
    {gs : CoarseSharedGrids} {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hSz : envTab.size = envs.length)
    (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {idx : ℕ} {e : CoarseEnvEntry} (hget : envTab.get idx = some e) :
    801000 ≤ e.sLoU ∧ e.sLoU ≤ e.sHiU ∧
    (e.cSci, e.sSci, e.fSci) = computeEnvAlpha1U gs e.cellB e.sLoU e.sHiU := by
  have hfin_supp : ∀ t : CoarseEnvTab, ∃ S : Finset ℕ, S.card = t.size ∧ ∀ k, k ∈ S ↔ (t.get k).isSome := by
    intro t
    induction t with
    | empty => exact ⟨∅, rfl, fun k => by simp [CoarseEnvTab.get]⟩
    | node e0 ev od ihev ihod =>
      rcases ihev with ⟨Se, hSe_c, hSe_m⟩
      rcases ihod with ⟨So, hSo_c, hSo_m⟩
      let S1 := Se.image (fun m => 2 * m + 1)
      let S2 := So.image (fun m => 2 * m + 2)
      refine ⟨insert 0 (S1 ∪ S2), ?_, ?_⟩
      · have h0not : 0 ∉ S1 ∪ S2 := by
          simp only [S1, S2, Finset.mem_union, Finset.mem_image]; rintro (⟨m, _, hm⟩ | ⟨m, _, hm⟩) <;> omega
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro k h1 h2
          rcases Finset.mem_image.mp h1 with ⟨m1, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨m2, _, heq⟩; omega
        rw [Finset.card_insert_of_notMem h0not, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun a b h => by omega),
          Finset.card_image_of_injective _ (fun a b h => by omega), hSe_c, hSo_c]
        simp only [CoarseEnvTab.size]; omega
      · intro k
        cases k with
        | zero => simp [CoarseEnvTab.get]
        | succ k' =>
          simp only [Finset.mem_insert, Finset.mem_union, S1, S2, Finset.mem_image, CoarseEnvTab.get]
          split_ifs with hpar
          · have hpar0 : k' % 2 = 0 := beq_iff_eq.mp hpar
            rw [← hSe_m]
            constructor
            · rintro (h0 | ⟨m, hm, hmk⟩ | ⟨m, _, hmk⟩)
              · exact False.elim h0
              · have : m = k' / 2 := by omega
                exact this ▸ hm
              · omega
            · intro hk; exact Or.inr (Or.inl ⟨k' / 2, hk, by omega⟩)
          · have hpar1 : k' % 2 ≠ 0 := fun h => hpar (beq_iff_eq.mpr h)
            rw [← hSo_m]
            constructor
            · rintro (h0 | ⟨m, _, hmk⟩ | ⟨m, hm, hmk⟩)
              · exact False.elim h0
              · omega
              · have : m = k' / 2 := by omega
                exact this ▸ hm
            · intro hk; exact Or.inr (Or.inr ⟨k' / 2, hk, by omega⟩)
  have hlist_ok : ∀ (start : ℕ) (xs : List CoarseEnvEntry),
      checkCoarseEnvList gs envTab start xs = true →
      ∀ j < xs.length, ∃ e', envTab.get (start + j) = some e' ∧
        801000 ≤ e'.sLoU ∧ e'.sLoU ≤ e'.sHiU ∧
        (e'.cSci, e'.sSci, e'.fSci) = computeEnvAlpha1U gs e'.cellB e'.sLoU e'.sHiU := by
    intro start xs
    induction xs generalizing start with
    | nil => intro _ j hj; simp at hj
    | cons hd tl ih =>
      intro hchk j hj
      simp only [checkCoarseEnvList, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hchk
      cases j with
      | zero =>
        exact ⟨hd, by simpa using hchk.1.1.1.1, hchk.1.1.1.2, hchk.1.1.2, hchk.1.2⟩
      | succ j' =>
        have h1 := ih (start + 1) hchk.2 j' (by simp at hj; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1] using h1
  rcases hfin_supp envTab with ⟨S, hS_card, hS_mem⟩
  have hsub : Finset.range envs.length ⊆ S := fun k hk => by
    rw [hS_mem]
    obtain ⟨e', he', _⟩ := hlist_ok 0 envs hEnvs k (Finset.mem_range.mp hk)
    simp only [Nat.zero_add] at he'
    simp [he']
  have heq_fin : Finset.range envs.length = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hS_card, hSz])
  have hidx_lt : idx < envs.length := by
    rw [← Finset.mem_range, heq_fin, hS_mem]; simp [hget]
  obtain ⟨e', he', h1, h2, h3⟩ := hlist_ok 0 envs hEnvs idx hidx_lt
  simp only [Nat.zero_add, hget, Option.some.injEq] at he'
  subst he'
  exact ⟨h1, h2, h3⟩

/-- Soundness of `evalCoarseSingleEnv` against `singleEnvReal` with linear Mellin moments! -/
theorem evalCoarseSingleEnv_sound
    {gs : CoarseSharedGrids} (hGrids : checkCoarseSharedGrids gs = true)
    {envTab : CoarseEnvTab} {cellB sLoU sHiU envIdx : ℕ}
    {massS logMS intS : SciHi}
    (heval : evalCoarseSingleEnv gs envTab cellB sLoU sHiU envIdx massS logMS = some intS)
    {c s f_c mass logM : ℝ}
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hf0 : 0 ≤ f_c) (hmass0 : 0 ≤ mass) (hlogM0 : 0 ≤ logM)
    (hEnv : ∀ e, envTab.get envIdx = some e →
      c ≤ e.cSci.val ∧ s ≤ e.sSci.val ∧ f_c ≤ e.fSci.val)
    (hmass : SciHi.MemUpper mass massS) (hlogM : SciHi.MemUpper logM logMS) :
    let Δ : ℝ := 1 / 1000
    let ksc : ℝ := Real.exp (3 * Δ / 2)
    let km0 : ℝ := (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / ksc
    let km1 : ℝ := (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / ksc
    SciHi.MemUpper (singleEnvReal km0 km1 ksc c s f_c mass logM) intS := by
  intro Δ ksc km0 km1
  have hGrids' := hGrids
  unfold checkCoarseSharedGrids at hGrids'
  simp only [Bool.and_eq_true, beq_iff_eq] at hGrids'
  have hmoms_eq : gs.linearMomentsSci = computeKernelMomentsSci := hGrids'.1.1.1.1.1.1.1.2
  have hexp32_eq : gs.expThreeHalfDelta = expSciHiRat 3 2000 := hGrids'.1.1.1.1.1.1.2
  unfold evalCoarseSingleEnv at heval
  cases hget : envTab.get envIdx with
  | none => simp [hget, Bind.bind, Option.bind] at heval
  | some e =>
    simp only [hget, Bind.bind, Option.bind] at heval
    split_ifs at heval with hbad1 hbad2
    simp only [Option.some.injEq] at heval
    have he_wf : e.cSci.isWF = true ∧ e.sSci.isWF = true ∧ e.fSci.isWF = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad2
      exact ⟨hbad2.1.1, hbad2.1.2, hbad2.2⟩
    obtain ⟨hc_le, hs_le, hf_le⟩ := hEnv e hget
    have hc_mem : SciHi.MemUpper c e.cSci := ⟨SciHi.mant_nonneg_of_isWF he_wf.1, hc_le⟩
    have hs_mem : SciHi.MemUpper s e.sSci := ⟨SciHi.mant_nonneg_of_isWF he_wf.2.1, hs_le⟩
    have hf_mem : SciHi.MemUpper f_c e.fSci := ⟨SciHi.mant_nonneg_of_isWF he_wf.2.2, hf_le⟩
    have hkm := computeKernelMomentsSci_sound
    have hksc_pos : 0 < ksc := Real.exp_pos _
    have hkm0_nn : 0 ≤ km0 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) hksc_pos.le
    have hkm1_nn : 0 ≤ km1 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)) hksc_pos.le
    have hkm0_mem : SciHi.MemUpper km0 gs.linearMomentsSci.1 := by
      rw [hmoms_eq]
      refine ⟨by decide, ?_⟩
      rw [div_le_iff₀ hksc_pos, mul_comm]; exact hkm.1
    have hkm1_mem : SciHi.MemUpper km1 gs.linearMomentsSci.2 := by
      rw [hmoms_eq]
      refine ⟨by decide, ?_⟩
      rw [div_le_iff₀ hksc_pos, mul_comm]; exact hkm.2.1
    have hksc_mem : SciHi.MemUpper ksc gs.expThreeHalfDelta := by
      rw [hexp32_eq]; exact hkm.2.2
    have hfixed_mem : SciHi.MemUpper (km0 * c + km1 * f_c)
        ((gs.linearMomentsSci.1.mul e.cSci).add (gs.linearMomentsSci.2.mul e.fSci)) :=
      SciHi.add_mem (mul_nonneg hkm0_nn hc0) (mul_nonneg hkm1_nn hf0)
        (SciHi.mul_mem hkm0_nn hc0 hkm0_mem hc_mem) (SciHi.mul_mem hkm1_nn hf0 hkm1_mem hf_mem)
    have hlogf_mem : SciHi.MemUpper (km0 * s) (gs.linearMomentsSci.1.mul e.sSci) :=
      SciHi.mul_mem hkm0_nn hs0 hkm0_mem hs_mem
    have hraw_mem : SciHi.MemUpper ((km0 * c + km1 * f_c) * mass + (km0 * s) * logM)
        ((((gs.linearMomentsSci.1.mul e.cSci).add (gs.linearMomentsSci.2.mul e.fSci)).mul massS).add
          ((gs.linearMomentsSci.1.mul e.sSci).mul logMS)) :=
      SciHi.add_mem (mul_nonneg (add_nonneg (mul_nonneg hkm0_nn hc0) (mul_nonneg hkm1_nn hf0)) hmass0)
        (mul_nonneg (mul_nonneg hkm0_nn hs0) hlogM0)
        (SciHi.mul_mem (add_nonneg (mul_nonneg hkm0_nn hc0) (mul_nonneg hkm1_nn hf0)) hmass0 hfixed_mem hmass)
        (SciHi.mul_mem (mul_nonneg hkm0_nn hs0) hlogM0 hlogf_mem hlogM)
    have hnum_nn : 0 ≤ ((km0 * c + km1 * f_c) * mass + (km0 * s) * logM) * ksc := by positivity
    have hnum_mem := SciHi.mul_mem (by positivity) hksc_pos.le hraw_mem hksc_mem
    have hpi_lo : (((GridI.ofRatParts 314 100).lo : ℝ) / (SCALE : ℝ)) ≤ Real.pi := by
      have h1 := (GridI.ofRatParts_mem 314 (den := 100) (by decide)).1
      have h2 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have h3 : ((314 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) = (3.14 : ℝ) := by norm_num
      linarith
    have hpi_pos : (0 : ℤ) < (GridI.ofRatParts 314 100).lo := by decide
    have hdiv_mem := SciHi.divPosLo_mem hnum_nn hpi_pos hpi_lo hnum_mem
    rw [← heval]
    have hrew : singleEnvReal km0 km1 ksc c s f_c mass logM =
        (((km0 * c + km1 * f_c) * mass + (km0 * s) * logM) * ksc) / Real.pi := by
      unfold singleEnvReal; ring
    rw [hrew]
    exact hdiv_mem

end BuchstabSwitchingK2.FiniteSlabs
