import Conjectures.Goldbach.ArcMajorFloor

namespace Task157fc25fe6d5e12bf37fe630Proof

open Finset Filter MeasureTheory GoldbachMajorArc
open scoped ComplexConjugate Topology

noncomputable section

private def cSet (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun m => n ≤ 3 * m ∧ 3 * m ≤ 2 * n)

private def cSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ cSet n, (ArithmeticFunction.vonMangoldt m : ℂ) * phase ((m : ℝ) * t)

private def cPrimeSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ cSet n, (primeWeight m : ℂ) * phase ((m : ℝ) * t)

private def cKernel (n : ℕ) (β : ℝ) : ℂ :=
  ∑ m ∈ cSet n, phase ((m : ℝ) * β)

private def cIntegrand (n : ℕ) (t : ℝ) : ℂ :=
  cSum n t ^ 2 * phase (-(n : ℝ) * t)

private def cQ (n : ℕ) : ℕ :=
  ⌊Real.log (n : ℝ) ^ (2 : ℕ)⌋₊

private def cDelta (n : ℕ) : ℝ :=
  Real.log (n : ℝ) ^ (2 : ℕ) / (n : ℝ)

private def cWin (n q a : ℕ) : Set ℝ :=
  Set.Icc (center q a - cDelta n) (center q a + cDelta n)

private def cArcs (n : ℕ) : Set ℝ :=
  ⋃ q ∈ Icc 1 (cQ n), ⋃ a ∈ numerators q, cWin n q a

private def cLeft (n q a : ℕ) : ℝ :=
  max (center q a - cDelta n) 0 - center q a

private def cRight (n q a : ℕ) : ℝ :=
  min (center q a + cDelta n) 1 - center q a

private def cActualPiece (n q a : ℕ) : ℂ :=
  ∫ β in cLeft n q a..cRight n q a, cIntegrand n (center q a + β)

private def cModelPoint (n q a : ℕ) (β : ℝ) : ℂ :=
  (unitMean q a * cKernel n β) ^ 2 * phase (-(n : ℝ) * (center q a + β))

private def cModelPiece (n q a : ℕ) : ℂ :=
  (unitMean q a ^ 2 * phase (-(n : ℝ) * center q a)) *
    ((∫ β in cLeft n q a..cRight n q a, ‖cKernel n β‖ ^ 2 : ℝ) : ℂ)

private def cKernelMass (n : ℕ) (b : ℝ) : ℝ :=
  ∫ β in -b..b, ‖cKernel n β‖ ^ 2

private lemma cPhase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private lemma cConj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma cNorm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma cDenom_one_phase (n : ℕ) : phase (-(n : ℝ)) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ)) using 2
  push_cast
  ring

private lemma cSet_eq_Ioc {n : ℕ} (hn : 1 ≤ n) :
    cSet n = Finset.Ioc ((n - 1) / 3) ((2 * n) / 3) := by
  ext m
  simp only [cSet, mem_filter, mem_range, mem_Ioc]
  omega

private lemma cSet_card_ge {n : ℕ} (hn : 12 ≤ n) :
    (n : ℝ) / 4 ≤ ((cSet n).card : ℝ) := by
  rw [cSet_eq_Ioc (by omega), Nat.card_Ioc]
  have hnat : n ≤ 4 * (2 * n / 3 - (n - 1) / 3) := by omega
  have hcast : (n : ℝ) ≤ 4 * ((2 * n / 3 - (n - 1) / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

private lemma cSum_sub_range {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℂ) :
    ∑ m ∈ cSet n, f m =
      (∑ m ∈ range ((2 * n) / 3 + 1), f m) - (∑ m ∈ range ((n - 1) / 3 + 1), f m) := by
  rw [cSet_eq_Ioc hn]
  have hle : (n - 1) / 3 + 1 ≤ (2 * n) / 3 + 1 := by omega
  have hsub : range ((n - 1) / 3 + 1) ⊆ range ((2 * n) / 3 + 1) :=
    range_mono hle
  have hsdiff : range ((2 * n) / 3 + 1) \ range ((n - 1) / 3 + 1) =
      Finset.Ioc ((n - 1) / 3) ((2 * n) / 3) := by
    ext m
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]
    omega
  have h := Finset.sum_sdiff hsub (f := f)
  rw [hsdiff] at h
  exact eq_sub_of_add_eq h

private lemma cPrimeSum_eq_sub {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    cPrimeSum n t = primeSum ((2 * n) / 3) t - primeSum ((n - 1) / 3) t := by
  unfold cPrimeSum primeSum
  exact cSum_sub_range hn _

private lemma cKernel_eq_sub {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    cKernel n β = kernel ((2 * n) / 3) β - kernel ((n - 1) / 3) β := by
  unfold cKernel kernel
  exact cSum_sub_range hn _

private lemma prefixError_mono {m n : ℕ} (hmn : m ≤ n) (r : ℝ) (A : ℂ) :
    prefixError m r A ≤ prefixError n r A := by
  unfold prefixError
  apply Finset.sup'_le
  intro k hk
  exact Finset.le_sup' (fun j => ‖∑ i ∈ range j, centerErrorTerm r A i‖)
    (mem_range.mpr (by have := mem_range.mp hk; omega))

private lemma cPrimeSum_approx {n : ℕ} (hn : 1 ≤ n) (r β : ℝ) (A : ℂ) :
    ‖cPrimeSum n (r + β) - A * cKernel n β‖ ≤
      2 * prefixError n r A * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
  rw [cPrimeSum_eq_sub hn, cKernel_eq_sub hn, mul_sub]
  have hrew :
      primeSum (2 * n / 3) (r + β) - primeSum ((n - 1) / 3) (r + β) -
        (A * kernel (2 * n / 3) β - A * kernel ((n - 1) / 3) β) =
      (primeSum (2 * n / 3) (r + β) - A * kernel (2 * n / 3) β) -
        (primeSum ((n - 1) / 3) (r + β) - A * kernel ((n - 1) / 3) β) := by ring
  rw [hrew]
  have h1 := shifted_sum_error (2 * n / 3) r β A
  have h2 := shifted_sum_error ((n - 1) / 3) r β A
  have hp1 : prefixError (2 * n / 3) r A ≤ prefixError n r A := prefixError_mono (by omega) r A
  have hp2 : prefixError ((n - 1) / 3) r A ≤ prefixError n r A := prefixError_mono (by omega) r A
  have hRle : ((2 * n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * n / 3 ≤ n)
  have hLle : (((n - 1) / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (n - 1) / 3 ≤ n)
  have hDnn : 0 ≤ prefixError n r A :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖∑ i ∈ range j, centerErrorTerm r A i‖)
      (mem_range.mpr (by omega : 0 < n + 2)))
  have h1' : ‖primeSum (2 * n / 3) (r + β) - A * kernel (2 * n / 3) β‖ ≤
      prefixError n r A * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
    refine h1.trans (mul_le_mul hp1 ?_ (by positivity) hDnn)
    have hmul : 2 * Real.pi * ((2 * n / 3 : ℕ) : ℝ) * |β| ≤ 2 * Real.pi * (n : ℝ) * |β| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRle (by positivity)) (abs_nonneg β)
    linarith
  have h2' : ‖primeSum ((n - 1) / 3) (r + β) - A * kernel ((n - 1) / 3) β‖ ≤
      prefixError n r A * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
    refine h2.trans (mul_le_mul hp2 ?_ (by positivity) hDnn)
    have hmul : 2 * Real.pi * (((n - 1) / 3 : ℕ) : ℝ) * |β| ≤ 2 * Real.pi * (n : ℝ) * |β| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLle (by positivity)) (abs_nonneg β)
    linarith
  calc
    _ ≤ ‖primeSum (2 * n / 3) (r + β) - A * kernel (2 * n / 3) β‖ +
        ‖primeSum ((n - 1) / 3) (r + β) - A * kernel ((n - 1) / 3) β‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

private lemma cPrimeWeight_le_vonMangoldt (m : ℕ) :
    primeWeight m ≤ ArithmeticFunction.vonMangoldt m := by
  unfold primeWeight
  split_ifs with hm
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hm]
  · exact ArithmeticFunction.vonMangoldt_nonneg

private lemma cSum_sub_cPrimeSum {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖cSum n t - cPrimeSum n t‖ ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  unfold cSum cPrimeSum
  rw [← sum_sub_distrib]
  have h1 :
      ‖∑ m ∈ cSet n, ((ArithmeticFunction.vonMangoldt m : ℂ) * phase ((m : ℝ) * t) -
          (primeWeight m : ℂ) * phase ((m : ℝ) * t))‖ ≤
        ∑ m ∈ cSet n, (ArithmeticFunction.vonMangoldt m - primeWeight m) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    rw [← sub_mul, norm_mul, cNorm_phase, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (cPrimeWeight_le_vonMangoldt m))]
  have hsub : cSet n ⊆ Finset.Ioc 0 n := by
    intro m hm
    simp only [cSet, mem_filter, mem_range, mem_Ioc] at hm ⊢
    omega
  have h2 : ∑ m ∈ cSet n, (ArithmeticFunction.vonMangoldt m - primeWeight m) ≤
      Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    have htot :
        ∑ m ∈ Finset.Ioc 0 n, (ArithmeticFunction.vonMangoldt m - primeWeight m) =
          Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
      simp only [sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, sum_filter,
        primeWeight]
    rw [← htot]
    exact sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
      sub_nonneg.mpr (cPrimeWeight_le_vonMangoldt m)
  exact (h1.trans h2).trans (Chebyshev.psi_sub_theta_le (by exact_mod_cast hn))

private lemma cSum_norm_le {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖cSum n t‖ ≤ Chebyshev.psi (n : ℝ) := by
  unfold cSum
  have h1 :
      ‖∑ m ∈ cSet n, (ArithmeticFunction.vonMangoldt m : ℂ) * phase ((m : ℝ) * t)‖ ≤
        ∑ m ∈ cSet n, ArithmeticFunction.vonMangoldt m := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    rw [norm_mul, cNorm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hsub : cSet n ⊆ Finset.Ioc 0 n := by
    intro m hm
    simp only [cSet, mem_filter, mem_range, mem_Ioc] at hm ⊢
    omega
  refine h1.trans ?_
  rw [Chebyshev.psi, Nat.floor_natCast]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

private lemma cUnitMean_norm (q a : ℕ) (hq : 0 < q) : ‖unitMean q a‖ ≤ 1 := by
  let U := (range q).filter (fun r => r.Coprime q)
  have hcard : U.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    have h : U = (range q).filter (fun r => q.Coprime r) := by ext k; simp [U, Nat.coprime_comm]
    rw [h]
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold unitMean
  rw [norm_div, Complex.norm_natCast, div_le_one hφ]
  refine (norm_sum_le _ _).trans ?_
  change ∑ r ∈ U, ‖phase ((r : ℝ) * ((a : ℝ) / q))‖ ≤ _
  simp only [cNorm_phase, sum_const, nsmul_eq_mul, mul_one, hcard, le_refl]

private lemma cKernel_norm_le (n : ℕ) (β : ℝ) : ‖cKernel n β‖ ≤ (n : ℝ) + 1 := by
  unfold cKernel
  refine (norm_sum_le _ _).trans ?_
  simp only [cNorm_phase, sum_const, nsmul_eq_mul, mul_one]
  have hle : (cSet n).card ≤ (range (n + 1)).card := card_le_card (filter_subset _ _)
  rw [card_range] at hle
  exact_mod_cast hle

private lemma cKernel_square_twist (n : ℕ) (β : ℝ) :
    cKernel n β ^ 2 * phase (-(n : ℝ) * β) = ((‖cKernel n β‖ ^ 2 : ℝ) : ℂ) := by
  have hsym : cKernel n β * phase (-(n : ℝ) * β) = conj (cKernel n β) := by
    unfold cKernel
    rw [sum_mul, map_sum]
    refine Finset.sum_nbij (fun m => n - m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [cSet, mem_filter, mem_range] at hm ⊢
      omega
    · intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, cSet, mem_filter, mem_range] at hm1 hm2
      omega
    · intro m hm
      simp only [Finset.mem_coe, cSet, mem_filter, mem_range] at hm
      refine ⟨n - m, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, cSet, mem_filter, mem_range]
      omega
    · intro m hm
      simp only [cSet, mem_filter, mem_range] at hm
      rw [← cPhase_add, cConj_phase, Nat.cast_sub (by omega : m ≤ n)]
      congr 1
      ring
  calc
    cKernel n β ^ 2 * phase (-(n : ℝ) * β) = cKernel n β * (cKernel n β * phase (-(n : ℝ) * β)) := by ring
    _ = cKernel n β * conj (cKernel n β) := by rw [hsym]
    _ = ((‖cKernel n β‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma cContinuous_kernel (n : ℕ) : Continuous (cKernel n) := by
  unfold cKernel phase
  fun_prop

private lemma cContinuous_integrand (n : ℕ) : Continuous (cIntegrand n) := by
  unfold cIntegrand cSum phase
  fun_prop

private lemma cKernel_on_zero_arc {n : ℕ} (hn : 12 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (1 / (6 * (n : ℝ)))) : (n : ℝ) / 8 ≤ ‖cKernel n t‖ := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnt := (le_div_iff₀ (show 0 < 6 * (n : ℝ) by positivity)).mp ht.2
  have hc : ∀ m ∈ cSet n, (1 / 2 : ℝ) ≤ (phase ((m : ℝ) * t)).re := by
    intro m hm
    rw [phase, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) ht.1)
    · linarith [Real.pi_pos]
    have hmle : m ≤ n := by
      have := mem_range.mp (mem_filter.mp hm).1
      omega
    have hm' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmle
    have hmt := mul_le_mul_of_nonneg_right hm' ht.1
    nlinarith only [mul_le_mul_of_nonneg_left hnt Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hmt Real.pi_pos.le]
  calc
    (n : ℝ) / 8 = ((n : ℝ) / 4) * (1 / 2) := by ring
    _ ≤ ((cSet n).card : ℝ) * (1 / 2) := by linarith [cSet_card_ge hn]
    _ = ∑ _m ∈ cSet n, (1 / 2 : ℝ) := by simp
    _ ≤ ∑ m ∈ cSet n, (phase ((m : ℝ) * t)).re := sum_le_sum hc
    _ = (cKernel n t).re := by rw [cKernel, Complex.re_sum]
    _ ≤ ‖cKernel n t‖ := Complex.re_le_norm _

private lemma cKernelMass_floor {n : ℕ} (hn : 12 ≤ n) {b : ℝ} (hb : 1 / (6 * (n : ℝ)) ≤ b) :
    (n : ℝ) / 384 ≤ cKernelMass n b := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let u : ℝ := 1 / (6 * (n : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hb0 : 0 ≤ b := hu.trans hb
  have hc := (cContinuous_kernel n).norm.pow 2
  calc
    (n : ℝ) / 384 = ∫ _t in (0 : ℝ)..u, ((n : ℝ) / 8) ^ 2 := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, u]
      field_simp
      ring
    _ ≤ ∫ t in (0 : ℝ)..u, ‖cKernel n t‖ ^ 2 :=
      intervalIntegral.integral_mono_on hu (by simp) (hc.intervalIntegrable _ _) fun _ ht =>
        pow_le_pow_left₀ (by positivity) (cKernel_on_zero_arc hn ht) 2
    _ ≤ cKernelMass n b :=
      intervalIntegral.integral_mono_interval (neg_nonpos.mpr hb0) hu hb
        (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable _ _)

private lemma cDelta_nonneg (n : ℕ) : 0 ≤ cDelta n := by
  unfold cDelta
  positivity

private lemma cQ_le_cutoff {n : ℕ} (hn : 16 ≤ n) : cQ n ≤ cutoff n := by
  unfold cQ cutoff
  have hlog_le : Real.log (n : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by
      have h1 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 2)
      have h2 : n < 2 ^ (Nat.log 2 (n + 2) + 1) := by omega
      exact_mod_cast h2
    have hl := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hlt
    rw [Real.log_pow] at hl
    have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hLge : 4 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
    have hLgeR : (4 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by exact_mod_cast hLge
    push_cast at hl
    nlinarith
  have hsq : Real.log (n : ℝ) ^ (2 : ℕ) ≤ ((Nat.log 2 (n + 2)) ^ 2 : ℕ) := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hlog_le 2
    simpa [Nat.cast_pow] using h1
  exact Nat.floor_le_of_le hsq

private lemma cCross_eq_of_overlap {n q r a b : ℕ} {t : ℝ}
    (hsep_cond : 2 * (cQ n : ℝ) ^ 2 * cDelta n < 1)
    (hq : q ∈ Icc 1 (cQ n)) (hr : r ∈ Icc 1 (cQ n))
    (ha : t ∈ cWin n q a) (hb : t ∈ cWin n r b) : a * r = b * q := by
  obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
  obtain ⟨hr1, hrQ⟩ := mem_Icc.mp hr
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hqQ' : (q : ℝ) ≤ (cQ n : ℝ) := by exact_mod_cast hqQ
  have hrQ' : (r : ℝ) ≤ (cQ n : ℝ) := by exact_mod_cast hrQ
  have hqr_le : (q : ℝ) * (r : ℝ) ≤ (cQ n : ℝ) ^ 2 := by nlinarith
  have h2d : 2 * cDelta n < 1 / ((q : ℝ) * (r : ℝ)) := by
    rw [lt_div_iff₀ (mul_pos hqR hrR)]
    have hdnn := cDelta_nonneg n
    nlinarith
  by_contra hne
  have hgap : 1 / ((q : ℝ) * (r : ℝ)) ≤ |(a : ℝ) / q - (b : ℝ) / r| := by
    rw [show (a : ℝ) / q - (b : ℝ) / r = ((a : ℝ) * r - (b : ℝ) * q) / ((q : ℝ) * r) by field_simp,
      abs_div, abs_of_pos (mul_pos hqR hrR)]
    apply (div_le_div_iff_of_pos_right (mul_pos hqR hrR)).mpr
    rcases lt_or_gt_of_ne hne with hab | hba
    · have h1 : (a : ℝ) * r + 1 ≤ (b : ℝ) * q := by exact_mod_cast Nat.succ_le_of_lt hab
      linarith [neg_le_abs ((a : ℝ) * r - (b : ℝ) * q)]
    · have h1 : (b : ℝ) * q + 1 ≤ (a : ℝ) * r := by exact_mod_cast Nat.succ_le_of_lt hba
      linarith [le_abs_self ((a : ℝ) * r - (b : ℝ) * q)]
  have h1 : |t - center q a| ≤ cDelta n := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have h2 : |t - center r b| ≤ cDelta n := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have htri := abs_sub_le (center q a) t (center r b)
  rw [abs_sub_comm (center q a) t] at htri
  unfold center at htri h1 h2
  linarith

private lemma cCenter_unique {n q r a b : ℕ} {t : ℝ}
    (hsep : 2 * (cQ n : ℝ) ^ 2 * cDelta n < 1)
    (hq : q ∈ Icc 1 (cQ n)) (hr : r ∈ Icc 1 (cQ n))
    (ha : a ∈ numerators q) (hb : b ∈ numerators r)
    (hta : t ∈ cWin n q a) (htb : t ∈ cWin n r b) : q = r ∧ a = b := by
  have he := cCross_eq_of_overlap hsep hq hr hta htb
  have hc := (mem_filter.mp ha).2
  have hc' := (mem_filter.mp hb).2
  have hqr : q ∣ r := hc.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
  have hrq : r ∣ q := hc'.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr hrq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (mem_Icc.mp hq).1 he⟩

private lemma cArc_indicator_sum {n : ℕ} (hsep : 2 * (cQ n : ℝ) ^ 2 * cDelta n < 1) (t : ℝ) :
    (cArcs n).indicator (cIntegrand n) t =
      ∑ q ∈ Icc 1 (cQ n), ∑ a ∈ numerators q, (cWin n q a).indicator (cIntegrand n) t := by
  classical
  by_cases ht : t ∈ cArcs n
  · rw [Set.indicator_of_mem ht]
    simp only [cArcs, Set.mem_iUnion] at ht
    obtain ⟨q, hq, a, ha, hw⟩ := ht
    symm
    calc
      _ = ∑ b ∈ numerators q, (cWin n q b).indicator (cIntegrand n) t := by
        apply sum_eq_single_of_mem q hq
        intro r hr hrq
        exact sum_eq_zero fun b hb =>
          Set.indicator_of_notMem (fun ht' => hrq (cCenter_unique hsep hr hq hb ha ht' hw).1) _
      _ = (cWin n q a).indicator (cIntegrand n) t := by
        exact sum_eq_single_of_mem a ha fun b hb hba =>
          Set.indicator_of_notMem (fun ht' => hba (cCenter_unique hsep hq hq hb ha ht' hw).2) _
      _ = cIntegrand n t := Set.indicator_of_mem hw _
  · rw [Set.indicator_of_notMem ht]
    symm
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro a ha
    exact Set.indicator_of_notMem (fun hw => ht (by
      simp only [cArcs, Set.mem_iUnion]
      exact ⟨q, hq, a, ha, hw⟩)) _

private lemma cClipped_order {n q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    -cDelta n ≤ cLeft n q a ∧ cLeft n q a ≤ cRight n q a ∧ cRight n q a ≤ cDelta n := by
  obtain ⟨h1, h2⟩ := center_in_unit hq ha
  have hw := cDelta_nonneg n
  unfold cLeft cRight
  refine ⟨by linarith [le_max_left (center q a - cDelta n) 0], ?_,
    by linarith [min_le_left (center q a + cDelta n) 1]⟩
  apply sub_le_sub_right
  exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)

private lemma cIndicator_clipped {n q a : ℕ} (hq : 0 < q) (ha : a ≤ q) (F : ℝ → ℂ) :
    (∫ t in (0 : ℝ)..1, (cWin n q a).indicator F t) =
      ∫ β in cLeft n q a..cRight n q a, F (center q a + β) := by
  rw [intervalIntegral.integral_comp_add_left]
  have h := (cClipped_order (n := n) hq ha).2.1
  unfold cLeft cRight at h ⊢
  simp only [add_sub_cancel]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    cWin, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.Icc_inter_Icc,
    intervalIntegral.integral_of_le (by linarith : max (center q a - cDelta n) 0 ≤ min (center q a + cDelta n) 1),
    ← integral_Icc_eq_integral_Ioc]

private lemma cMajor_split {n : ℕ} (hsep : 2 * (cQ n : ℝ) ^ 2 * cDelta n < 1) :
    (∫ t in (0 : ℝ)..1, (cArcs n).indicator (cIntegrand n) t) =
      ∑ q ∈ Icc 1 (cQ n), ∑ a ∈ numerators q, cActualPiece n q a := by
  have hcont := cContinuous_integrand n
  have hInt (q a : ℕ) : IntervalIntegrable ((cWin n q a).indicator (cIntegrand n)) volume 0 1 :=
    ⟨(hcont.intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      (hcont.intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  simp_rw [cArc_indicator_sum hsep]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro q hq
    rw [intervalIntegral.integral_finsetSum (fun a _ => hInt q a)]
    exact sum_congr rfl fun a ha => cIndicator_clipped (mem_Icc.mp hq).1
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)) _
  · intro q _
    exact ⟨integrable_finsetSum _ (fun a _ => (hInt q a).1),
      integrable_finsetSum _ (fun a _ => (hInt q a).2)⟩

private lemma cModel_piece_eq (n q a : ℕ) :
    (∫ β in cLeft n q a..cRight n q a, cModelPoint n q a β) = cModelPiece n q a := by
  have h (β : ℝ) : cModelPoint n q a β =
      (unitMean q a ^ 2 * phase (-(n : ℝ) * center q a)) * ((‖cKernel n β‖ ^ 2 : ℝ) : ℂ) := by
    rw [cModelPoint, ← cKernel_square_twist, mul_add, cPhase_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rfl

private lemma cInterior_order {q a : ℕ} (hq : 1 < q) (ha : a ∈ numerators q) : 0 < a ∧ a < q := by
  obtain ⟨h, hc⟩ := mem_filter.mp ha
  have hle : a ≤ q := Nat.le_of_lt_succ (mem_range.mp h)
  have ha0 : a ≠ 0 := by rintro rfl; simp [Nat.Coprime] at hc; omega
  have hne : a ≠ q := by rintro rfl; simp [Nat.Coprime] at hc; omega
  omega

private lemma cDelta_le_inv_q {n q : ℕ} (hsep : 2 * (cQ n : ℝ) ^ 2 * cDelta n < 1)
    (hq1 : 1 ≤ q) (hqQ : q ≤ cQ n) : cDelta n ≤ 1 / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hqQ' : (q : ℝ) ≤ (cQ n : ℝ) := by exact_mod_cast hqQ
  have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqle : (q : ℝ) ≤ (cQ n : ℝ) ^ 2 := by nlinarith
  have hdnn := cDelta_nonneg n
  rw [le_div_iff₀ hqR]
  nlinarith

private lemma cUncut {n q a : ℕ} (hsep : 2 * (cQ n : ℝ) ^ 2 * cDelta n < 1)
    (hq : 1 < q) (hqQ : q ≤ cQ n) (ha : a ∈ numerators q) :
    cLeft n q a = -cDelta n ∧ cRight n q a = cDelta n := by
  obtain ⟨ha1, haq⟩ := cInterior_order hq ha
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hw := cDelta_le_inv_q hsep (by omega) hqQ
  have hc1 : 1 / (q : ℝ) ≤ center q a :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha1) hqR.le
  have hc2 : center q a + 1 / (q : ℝ) ≤ 1 := by
    rw [center, ← add_div, div_le_one hqR]
    exact_mod_cast Nat.succ_le_of_lt haq
  unfold cLeft cRight
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  constructor <;> ring

private lemma cEndpoint_models {n : ℕ} (hsep : 2 * (cQ n : ℝ) ^ 2 * cDelta n < 1) (hQ1 : 1 ≤ cQ n) :
    (∑ a ∈ numerators 1, cModelPiece n 1 a) = (cKernelMass n (cDelta n) : ℂ) := by
  let w := cDelta n
  have hw : 0 ≤ w := cDelta_nonneg n
  have hw1 : w ≤ 1 := by
    have h := cDelta_le_inv_q hsep le_rfl hQ1
    simpa [w] using h
  have h0 : cLeft n 1 0 = 0 ∧ cRight n 1 0 = w := by
    change max (0 / (1 : ℝ) - w) 0 - 0 / 1 = 0 ∧ min (0 / 1 + w) 1 - 0 / 1 = w
    simp [hw, hw1]
  have h1 : cLeft n 1 1 = -w ∧ cRight n 1 1 = 0 := by
    change max (1 / (1 : ℝ) - w) 0 - 1 / 1 = -w ∧ min (1 / 1 + w) 1 - 1 / 1 = 0
    rw [one_div_one, max_eq_left (by linarith), min_eq_right (by linarith)]
    constructor <;> ring
  have hu (a : ℕ) : unitMean 1 a = 1 := by rw [unitMean_eq_ram (by simp), ram_one]; simp
  have hker : Continuous (fun β => ‖cKernel n β‖ ^ 2) := (cContinuous_kernel n).norm.pow 2
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hker.intervalIntegrable (μ := volume) (-w) 0) (hker.intervalIntegrable 0 w)
  have hnSet : numerators 1 = {0, 1} := by decide
  rw [hnSet]
  simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), sum_singleton, cModelPiece,
    h0.1, h0.2, h1.1, h1.2, hu, center, Nat.cast_zero, Nat.cast_one, div_one, mul_zero, mul_one,
    one_pow, one_mul, cDenom_one_phase]
  have hz : phase 0 = 1 := by simp [phase]
  rw [hz, one_mul, add_comm, ← Complex.ofReal_add, hadd]
  rfl

private lemma cModel_by_denominator {n q : ℕ} (hsep : 2 * (cQ n : ℝ) ^ 2 * cDelta n < 1)
    (hq1 : 1 ≤ q) (hqQ : q ≤ cQ n) :
    (∑ a ∈ numerators q, cModelPiece n q a) = coefficient q n * (cKernelMass n (cDelta n) : ℂ) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq
  · rw [coefficient_one, one_mul]
    exact cEndpoint_models hsep hqQ
  · have hs : numerators q = (range q).filter (fun a => a.Coprime q) := by
      ext a
      constructor
      · intro ha
        exact mem_filter.mpr ⟨mem_range.mpr (cInterior_order hq ha).2, (mem_filter.mp ha).2⟩
      · intro ha
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (mem_filter.mp ha).1; omega),
          (mem_filter.mp ha).2⟩
    rw [← sum_centers_eq_coefficient, ← hs, sum_mul]
    apply sum_congr rfl
    intro a ha
    obtain ⟨hl, hr⟩ := cUncut hsep hq hqQ ha
    simp only [cModelPiece, hl, hr, cKernelMass, center]

private lemma cModel_linear_floor {n : ℕ} (hn : 12 ≤ n) (heven : Even n)
    (hsep : 2 * (cQ n : ℝ) ^ 2 * cDelta n < 1) (hQ1 : 1 ≤ cQ n)
    (hdel : 1 / (6 * (n : ℝ)) ≤ cDelta n) :
    (n : ℝ) / 1152 ≤
      (∑ q ∈ Icc 1 (cQ n), ∑ a ∈ numerators q, cModelPiece n q a).re := by
  have hsum :
      (∑ q ∈ Icc 1 (cQ n), ∑ a ∈ numerators q, cModelPiece n q a) =
        ∑ q ∈ Icc 1 (cQ n), coefficient q n * (cKernelMass n (cDelta n) : ℂ) :=
    sum_congr rfl fun q hq => cModel_by_denominator hsep (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
  rw [hsum, Complex.re_sum]
  let W : ℕ → ℝ := fun q => if q ≤ cQ n then cKernelMass n (cDelta n) else 0
  have hmass_nn : 0 ≤ cKernelMass n (cDelta n) :=
    intervalIntegral.integral_nonneg (by linarith [cDelta_nonneg n]) fun _ _ => sq_nonneg _
  have hWnn : ∀ k, 0 ≤ W k := by
    intro k; dsimp [W]; split_ifs <;> [exact hmass_nn; exact le_rfl]
  have hWmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i := by
    intro i j _ hij
    dsimp [W]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact hmass_nn
    · exact le_rfl
  have hWcut : ∀ q, cQ n < q → W q = 0 := by
    intro q hq; dsimp [W]; simp [not_le.mpr hq]
  have harith := arithmetic_floor (Q := cQ n) heven W hWnn hWmono hWcut
  have hW1 : W 1 = cKernelMass n (cDelta n) := by dsimp [W]; simp [hQ1]
  have hre_eq :
      ∑ q ∈ Icc 1 (cQ n), (coefficient q n * (cKernelMass n (cDelta n) : ℂ)).re =
        ∑ q ∈ Icc 1 (cQ n), (coefficient q n).re * W q := by
    refine sum_congr rfl fun q hq => ?_
    simp [Complex.mul_re, W, (mem_Icc.mp hq).2]
  rw [hre_eq]
  have hkm := cKernelMass_floor hn hdel
  linarith [harith, hW1]

private lemma cIntegral_eq_re_indicator {n : ℕ} :
    (∫ t in Set.Ioc (0 : ℝ) 1 ∩ cArcs n, (cIntegrand n t).re) =
      (∫ t in (0 : ℝ)..1, (cArcs n).indicator (cIntegrand n) t).re := by
  have hmeas : MeasurableSet (cArcs n) := by
    unfold cArcs
    refine MeasurableSet.biUnion (Set.to_countable _) fun q _ =>
      MeasurableSet.biUnion (Set.to_countable _) fun a _ => measurableSet_Icc
  have hcont := cContinuous_integrand n
  have hint : IntervalIntegrable ((cArcs n).indicator (cIntegrand n)) volume 0 1 :=
    ⟨(hcont.intervalIntegrable 0 1).1.indicator hmeas,
      (hcont.intervalIntegrable 0 1).2.indicator hmeas⟩
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  change (∫ t in (0 : ℝ)..1, ((cArcs n).indicator (cIntegrand n) t).re) =
      (∫ t in (0 : ℝ)..1, (cArcs n).indicator (cIntegrand n) t).re at hre
  rw [← hre, intervalIntegral.integral_of_le zero_le_one]
  have hpt : (fun t => ((cArcs n).indicator (cIntegrand n) t).re) =
      (cArcs n).indicator (fun t => (cIntegrand n t).re) := by
    ext t
    by_cases ht : t ∈ cArcs n <;> simp [ht]
  rw [hpt, integral_indicator hmeas, Measure.restrict_restrict hmeas, Set.inter_comm]

private lemma cPiece_error_bound {n q a : ℕ} (hn : 16 ≤ n) (hq1 : 1 ≤ q) (hqQ : q ≤ cQ n)
    (ha : a ≤ q) {M : ℝ} (hM : 0 < M) (hL1 : 1 ≤ Real.log (n : ℝ))
    (hpre : prefixError n ((a : ℝ) / q) (unitMean q a) ≤ (q : ℝ) * errorEnvelope M n) :
    ‖cActualPiece n q a - cModelPiece n q a‖ ≤
      2 * cDelta n *
        ((2 + 2 * (1 + 2 * Real.pi)) * Real.log (n : ℝ) ^ 4 * errorEnvelope M n) *
        ((Real.log 4 + 4) * (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hq0 : 0 < q := by omega
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hE : 0 ≤ errorEnvelope M n := by unfold errorEnvelope; positivity
  have hq_le_L2 : (q : ℝ) ≤ Real.log (n : ℝ) ^ 2 :=
    (show (q : ℝ) ≤ (cQ n : ℝ) by exact_mod_cast hqQ).trans
      (Nat.floor_le (by positivity))
  have hsqrt_le_E : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ errorEnvelope M n := by
    unfold errorEnvelope
    have h1 : 0 ≤ M * 2 ^ 16 * (n : ℝ) / Real.log (n : ℝ) ^ 16 := by positivity
    have h2 : 0 ≤ 32 * Real.log (n : ℝ) ^ 3 := by positivity
    have h3 : 0 ≤ (Real.log 4 + 1) * (Real.sqrt (n : ℝ) + 1) := by positivity
    linarith
  have hL2_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
  have hL4_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 4 := by nlinarith
  have hpt : ∀ β ∈ Set.Icc (-cDelta n) (cDelta n),
      ‖cIntegrand n (center q a + β) - cModelPoint n q a β‖ ≤
        ((2 + 2 * (1 + 2 * Real.pi)) * Real.log (n : ℝ) ^ 4 * errorEnvelope M n) *
          ((Real.log 4 + 4) * (n : ℝ)) := by
    intro β hβ
    have hβabs : |β| ≤ cDelta n := abs_le.mpr hβ
    have hnβ : (n : ℝ) * |β| ≤ Real.log (n : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hβabs hnpos.le
      unfold cDelta at h
      rwa [mul_div_cancel₀ _ hnpos.ne'] at h
    have hdiff1 := cSum_sub_cPrimeSum hn1 (center q a + β)
    have hdiff2 := cPrimeSum_approx hn1 (center q a) β (unitMean q a)
    have hdiff : ‖cSum n (center q a + β) - unitMean q a * cKernel n β‖ ≤
        (2 + 2 * (1 + 2 * Real.pi)) * Real.log (n : ℝ) ^ 4 * errorEnvelope M n := by
      have htri :
          ‖cSum n (center q a + β) - unitMean q a * cKernel n β‖ ≤
            ‖cSum n (center q a + β) - cPrimeSum n (center q a + β)‖ +
            ‖cPrimeSum n (center q a + β) - unitMean q a * cKernel n β‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (cSum n (center q a + β) - cPrimeSum n (center q a + β))
            (cPrimeSum n (center q a + β) - unitMean q a * cKernel n β)
      have hpre' : prefixError n (center q a) (unitMean q a) ≤
          Real.log (n : ℝ) ^ 2 * errorEnvelope M n := by
        unfold center
        exact hpre.trans (mul_le_mul_of_nonneg_right hq_le_L2 hE)
      have hfac : 1 + 2 * Real.pi * (n : ℝ) * |β| ≤ (1 + 2 * Real.pi) * Real.log (n : ℝ) ^ 2 := by
        nlinarith [Real.pi_pos, hL2_ge1, hnβ]
      have hterm2 :
          2 * prefixError n (center q a) (unitMean q a) * (1 + 2 * Real.pi * (n : ℝ) * |β|) ≤
            2 * (1 + 2 * Real.pi) * Real.log (n : ℝ) ^ 4 * errorEnvelope M n := by
        have h1 : 2 * prefixError n (center q a) (unitMean q a) ≤
            2 * Real.log (n : ℝ) ^ 2 * errorEnvelope M n := by linarith
        have hnn : 0 ≤ 1 + 2 * Real.pi * (n : ℝ) * |β| := by positivity
        calc
          _ ≤ (2 * Real.log (n : ℝ) ^ 2 * errorEnvelope M n) *
              ((1 + 2 * Real.pi) * Real.log (n : ℝ) ^ 2) :=
            mul_le_mul h1 hfac hnn (by positivity)
          _ = 2 * (1 + 2 * Real.pi) * Real.log (n : ℝ) ^ 4 * errorEnvelope M n := by ring
      have hterm1 : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
          2 * Real.log (n : ℝ) ^ 4 * errorEnvelope M n := by
        nlinarith [hsqrt_le_E, hL4_ge1, hE]
      linarith
    have hplus : ‖cSum n (center q a + β) + unitMean q a * cKernel n β‖ ≤
        (Real.log 4 + 4) * (n : ℝ) := by
      have hpsi : Chebyshev.psi (n : ℝ) ≤ (Real.log 4 + 2) * (n : ℝ) := by
        have hth := Chebyshev.theta_le_log4_mul_x hnpos.le
        have hst := Chebyshev.psi_sub_theta_le (by linarith : (1 : ℝ) ≤ (n : ℝ))
        have hlog_le_sqrt : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hnpos)
          rw [Real.log_sqrt hnpos.le] at h1
          have h2 : Real.log (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) - 1) := by linarith
          have hsq : Real.sqrt (n : ℝ) ≥ 4 := by
            rw [ge_iff_le, Real.le_sqrt (by norm_num) hnpos.le]
            linarith
          have hlog_le2 : Real.log (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) / 2) := by
            have h3 : Real.log (Real.sqrt (n : ℝ) / 2) ≤ Real.sqrt (n : ℝ) / 2 - 1 :=
              Real.log_le_sub_one_of_pos (by linarith)
            rw [Real.log_div (Real.sqrt_pos.mpr hnpos).ne' (by norm_num), Real.log_sqrt hnpos.le] at h3
            have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            linarith
          linarith
        have hprod : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
          calc
            Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_le_sqrt (Real.sqrt_nonneg _)
            _ = (n : ℝ) := Real.mul_self_sqrt hnpos.le
        linarith
      have hs1 : ‖cSum n (center q a + β)‖ ≤ (Real.log 4 + 2) * (n : ℝ) :=
        (cSum_norm_le hn1 _).trans hpsi
      have hs2 : ‖unitMean q a * cKernel n β‖ ≤ 2 * (n : ℝ) := by
        rw [norm_mul]
        have h1 := cUnitMean_norm q a hq0
        have h2 := cKernel_norm_le n β
        calc
          ‖unitMean q a‖ * ‖cKernel n β‖ ≤ 1 * ((n : ℝ) + 1) :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ ≤ 2 * (n : ℝ) := by linarith
      exact (norm_add_le _ _).trans (by linarith)
    unfold cIntegrand cModelPoint
    rw [← sub_mul, norm_mul, cNorm_phase, mul_one,
      show cSum n (center q a + β) ^ 2 - (unitMean q a * cKernel n β) ^ 2 =
        (cSum n (center q a + β) - unitMean q a * cKernel n β) *
        (cSum n (center q a + β) + unitMean q a * cKernel n β) by ring, norm_mul]
    exact mul_le_mul hdiff hplus (norm_nonneg _) (by positivity)
  have hi : Continuous (fun β => cIntegrand n (center q a + β)) :=
    (cContinuous_integrand n).comp (continuous_const.add continuous_id)
  have hm : Continuous (cModelPoint n q a) := by
    unfold cModelPoint cKernel phase
    fun_prop
  have ⟨hl, hord, hr⟩ := cClipped_order (n := n) hq0 ha
  rw [cActualPiece, ← cModel_piece_eq,
    ← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hm.intervalIntegrable _ _)]
  have hnorm_le :
      ‖∫ β in cLeft n q a..cRight n q a, (cIntegrand n (center q a + β) - cModelPoint n q a β)‖ ≤
        ∫ β in (-cDelta n)..(cDelta n), ‖cIntegrand n (center q a + β) - cModelPoint n q a β‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hord).trans ?_
    exact intervalIntegral.integral_mono_interval hl hord hr
      (Eventually.of_forall fun _ => norm_nonneg _)
      ((hi.sub hm).norm.intervalIntegrable _ _)
  refine hnorm_le.trans ?_
  calc
    ∫ β in (-cDelta n)..(cDelta n), ‖cIntegrand n (center q a + β) - cModelPoint n q a β‖
      ≤ ∫ _β in (-cDelta n)..(cDelta n),
          ((2 + 2 * (1 + 2 * Real.pi)) * Real.log (n : ℝ) ^ 4 * errorEnvelope M n) *
            ((Real.log 4 + 4) * (n : ℝ)) :=
        intervalIntegral.integral_mono_on (by linarith [cDelta_nonneg n])
          ((hi.sub hm).norm.intervalIntegrable _ _) (by simp) hpt
    _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

private lemma log_pow_div_self_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ k / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

end
end Task157fc25fe6d5e12bf37fe630Proof

theorem Conjectures.Cuts.Task157fc25fe6d5e12bf37fe630 :
    ∃ (x1 : ℝ),
      (0 : ℝ) < x1 ∧
        ∃ (x2 : ℕ),
          ∀ (x3 : ℕ),
            x2 ≤ x3 →
              have x5 : ℕ := (2 : ℕ) ^ x3;
              have x6 : Finset ℕ :=
                {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};
              have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x7) * Complex.I);
              have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ x6, ↑(ArithmeticFunction.vonMangoldt x9) * x7 (↑x9 * x8);
              have x9 : ℕ := ⌊Real.log ↑x5 ^ (2 : ℕ)⌋₊;
              have x10 : ℝ := Real.log ↑x5 ^ (2 : ℕ) / ↑x5;
              have x11 : Set ℝ :=
                ⋃ x11 ∈ Finset.Icc (1 : ℕ) x9,
                  ⋃ x13 ∈ {x14 ∈ Finset.range (x11 + (1 : ℕ)) | x14.Coprime x11},
                    Set.Icc (↑x13 / ↑x11 - x10) (↑x13 / ↑x11 + x10);
              x1 * ↑x5 ≤ ∫ (x12 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ x11, (x8 x12 ^ (2 : ℕ) * x7 (-↑x5 * x12)).re := by
  open Finset Filter MeasureTheory GoldbachMajorArc Task157fc25fe6d5e12bf37fe630Proof in
  obtain ⟨M, hM, hpre_ev⟩ := uniform_prefix_error
  let Cconst : ℝ := 4 * (2 + 2 * (1 + 2 * Real.pi)) * (Real.log 4 + 4)
  have hCpos : 0 < Cconst := by dsimp [Cconst]; positivity
  have hlim_err := (envelope_saving M).const_mul Cconst
  simp only [mul_zero] at hlim_err
  have hlim_sep := (log_pow_div_self_tendsto 6).const_mul (2 : ℝ)
  simp only [mul_zero] at hlim_sep
  have hlim_log := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev : ∀ᶠ n : ℕ in atTop,
      16 ≤ n ∧
      (1 : ℝ) ≤ Real.log (n : ℝ) ∧
      2 * (cQ n : ℝ) ^ 2 * cDelta n < 1 ∧
      1 / (6 * (n : ℝ)) ≤ cDelta n ∧
      (∀ q a : ℕ, 0 < q → q ≤ cutoff n → prefixError n ((a : ℝ) / q) (unitMean q a) ≤ (q : ℝ) * errorEnvelope M n) ∧
      Cconst * (Real.log (n : ℝ) ^ 10 * errorEnvelope M n / (n : ℝ)) < 1 / 2304 := by
    filter_upwards [eventually_ge_atTop (16 : ℕ), hlim_log.eventually_ge_atTop 1,
      hlim_sep.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
      hpre_ev, hlim_err.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2304)] with n hn hL hsep hpre herr
    change (1 : ℝ) ≤ Real.log (n : ℝ) at hL
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hQle : (cQ n : ℝ) ≤ Real.log (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
    have hQsq : (cQ n : ℝ) ^ 2 ≤ Real.log (n : ℝ) ^ 4 := by nlinarith
    have hsep' : 2 * (cQ n : ℝ) ^ 2 * cDelta n < 1 := by
      have hdnn := cDelta_nonneg n
      have h1 : 2 * (cQ n : ℝ) ^ 2 * cDelta n ≤ 2 * (Real.log (n : ℝ) ^ 6 / (n : ℝ)) := by
        unfold cDelta
        have hmul : (cQ n : ℝ) ^ 2 * Real.log (n : ℝ) ^ 2 ≤ Real.log (n : ℝ) ^ 6 := by nlinarith
        have hdiv : (cQ n : ℝ) ^ 2 * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) ≤
            Real.log (n : ℝ) ^ 6 / (n : ℝ) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hmul hnpos.le
        linarith
      exact lt_of_le_of_lt h1 hsep
    have hdel : 1 / (6 * (n : ℝ)) ≤ cDelta n := by
      unfold cDelta
      rw [div_le_div_iff₀ (by positivity) hnpos]
      have hL2 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    refine ⟨hn, hL, hsep', hdel, hpre, ?_⟩
    simpa only [Function.comp_def] using herr
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨1 / 2304, by norm_num, max 4 N₀, fun k hk => ?_⟩
  have hn_ge : N₀ ≤ 2 ^ k := by
    have hk1 : N₀ ≤ k := le_trans (le_max_right 4 N₀) hk
    exact le_trans hk1 (Nat.le_of_lt (Nat.lt_two_pow_self))
  obtain ⟨hn16, hL1, hsep, hdel, hpre, herr⟩ := hN₀ (2 ^ k) hn_ge
  have hk4 : 4 ≤ k := le_trans (le_max_left 4 N₀) hk
  have heven : Even ((2 : ℕ) ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hQ1 : 1 ≤ cQ (2 ^ k) := by
    unfold cQ
    exact Nat.le_floor (by rw [Nat.cast_one]; nlinarith [hL1])
  change (1 / 2304 : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤
    ∫ t in Set.Ioc (0 : ℝ) 1 ∩ cArcs (2 ^ k), (cIntegrand (2 ^ k) t).re
  rw [cIntegral_eq_re_indicator, cMajor_split hsep]
  have hfloor := cModel_linear_floor (by omega) heven hsep hQ1 hdel
  have hnpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hE : 0 ≤ errorEnvelope M (2 ^ k) := by unfold errorEnvelope; positivity
  have hQle : (cQ (2 ^ k) : ℝ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hQ1R : (1 : ℝ) ≤ (cQ (2 ^ k) : ℝ) := by exact_mod_cast hQ1
  have hdiff_norm :
      ‖(∑ q ∈ Icc 1 (cQ (2 ^ k)), ∑ a ∈ numerators q, cActualPiece (2 ^ k) q a) -
       (∑ q ∈ Icc 1 (cQ (2 ^ k)), ∑ a ∈ numerators q, cModelPiece (2 ^ k) q a)‖ ≤
        Cconst * (Real.log ((2 ^ k : ℕ) : ℝ) ^ 10 * errorEnvelope M (2 ^ k)) := by
    rw [← sum_sub_distrib]
    let B : ℝ :=
      2 * cDelta (2 ^ k) *
        ((2 + 2 * (1 + 2 * Real.pi)) * Real.log ((2 ^ k : ℕ) : ℝ) ^ 4 * errorEnvelope M (2 ^ k)) *
        ((Real.log 4 + 4) * ((2 ^ k : ℕ) : ℝ))
    have hBnn : 0 ≤ B := by
      dsimp [B]
      have hcd := cDelta_nonneg (2 ^ k)
      positivity
    have h1 :
        ‖∑ q ∈ Icc 1 (cQ (2 ^ k)),
            (∑ a ∈ numerators q, cActualPiece (2 ^ k) q a -
             ∑ a ∈ numerators q, cModelPiece (2 ^ k) q a)‖ ≤
          ∑ _q ∈ Icc 1 (cQ (2 ^ k)), ((cQ (2 ^ k) : ℝ) + 1) * B := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      rw [← sum_sub_distrib]
      have hq1 := (mem_Icc.mp hq).1
      have hqQ := (mem_Icc.mp hq).2
      have hqcut : q ≤ cutoff (2 ^ k) := le_trans hqQ (cQ_le_cutoff hn16)
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ a ∈ numerators q, ‖cActualPiece (2 ^ k) q a - cModelPiece (2 ^ k) q a‖
          ≤ ∑ _a ∈ numerators q, B :=
            sum_le_sum fun a ha =>
              cPiece_error_bound hn16 hq1 hqQ (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1))
                hM hL1 (hpre q a hq1 hqcut)
        _ = ((numerators q).card : ℝ) * B := by simp
        _ ≤ ((cQ (2 ^ k) : ℝ) + 1) * B := by
            apply mul_le_mul_of_nonneg_right _ hBnn
            have hle : (numerators q).card ≤ q + 1 := by
              calc
                (numerators q).card ≤ (range (q + 1)).card := card_le_card (filter_subset _ _)
                _ = q + 1 := card_range _
            exact_mod_cast (le_trans hle (Nat.add_le_add_right hqQ 1))
    refine h1.trans ?_
    simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have h2 : (cQ (2 ^ k) : ℝ) * ((cQ (2 ^ k) : ℝ) + 1) ≤ 2 * Real.log ((2 ^ k : ℕ) : ℝ) ^ 4 := by
      nlinarith
    have hB_eq : B =
        2 * (2 + 2 * (1 + 2 * Real.pi)) * (Real.log 4 + 4) *
          (Real.log ((2 ^ k : ℕ) : ℝ) ^ 6 * errorEnvelope M (2 ^ k)) := by
      dsimp [B, cDelta]
      field_simp [hnpos.ne']
    calc
      (cQ (2 ^ k) : ℝ) * (((cQ (2 ^ k) : ℝ) + 1) * B)
        = ((cQ (2 ^ k) : ℝ) * ((cQ (2 ^ k) : ℝ) + 1)) * B := by ring
      _ ≤ (2 * Real.log ((2 ^ k : ℕ) : ℝ) ^ 4) * B := mul_le_mul_of_nonneg_right h2 hBnn
      _ = Cconst * (Real.log ((2 ^ k : ℕ) : ℝ) ^ 10 * errorEnvelope M (2 ^ k)) := by
          rw [hB_eq]; dsimp [Cconst]; ring
  have hdiff_small :
      Cconst * (Real.log ((2 ^ k : ℕ) : ℝ) ^ 10 * errorEnvelope M (2 ^ k)) ≤
        ((2 ^ k : ℕ) : ℝ) / 2304 := by
    have hmul := mul_le_mul_of_nonneg_right herr.le hnpos.le
    have heq :
        Cconst * (Real.log ((2 ^ k : ℕ) : ℝ) ^ 10 * errorEnvelope M (2 ^ k) / ((2 ^ k : ℕ) : ℝ)) *
          ((2 ^ k : ℕ) : ℝ) =
        Cconst * (Real.log ((2 ^ k : ℕ) : ℝ) ^ 10 * errorEnvelope M (2 ^ k)) := by
      field_simp [hnpos.ne']
    rw [heq] at hmul
    linarith
  have hre_diff :
      |((∑ q ∈ Icc 1 (cQ (2 ^ k)), ∑ a ∈ numerators q, cActualPiece (2 ^ k) q a).re) -
       ((∑ q ∈ Icc 1 (cQ (2 ^ k)), ∑ a ∈ numerators q, cModelPiece (2 ^ k) q a).re)| ≤
        ((2 ^ k : ℕ) : ℝ) / 2304 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hdiff_norm.trans hdiff_small)
  have habs := abs_le.mp hre_diff
  linarith [hfloor, habs.1]
