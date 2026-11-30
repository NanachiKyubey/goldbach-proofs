import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.DiscreteParseval
import Conjectures.Goldbach.QuarticSquareSlice

namespace GoldbachShortCofactorDiagonalOfficialAux

open Finset

noncomputable def residueMass (c : ℕ → ℂ) (N q r : ℕ) : ℂ :=
  ∑ m ∈ (range N).filter (fun m => m % q = r), c m


noncomputable def centeredResidue (c : ℕ → ℂ) (N q r : ℕ) : ℂ :=
  residueMass c N q r - (∑ m ∈ range N, c m) / (q : ℂ)

theorem sum_eq_centered_residue_sum (c : ℕ → ℂ) {N q : ℕ} {z : ℂ}
    (hq : 0 < q) (hzq : z ^ q = 1) (hne : z ≠ 1) :
    (∑ m ∈ range N, c m * z ^ m) = ∑ r ∈ range q, centeredResidue c N q r * z ^ r := by
  have hzSum : (∑ r ∈ range q, z ^ r) = 0 := by
    have hgeom := geom_sum_mul z q
    rw [hzq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
  have hgroup :
      (∑ r ∈ range q, residueMass c N q r * z ^ r) =
        ∑ m ∈ range N, c m * z ^ m := by
    calc
      _ = ∑ r ∈ range q, ∑ m ∈ (range N).filter (fun m => m % q = r),
          c m * z ^ (m % q) := by
        apply sum_congr rfl
        intro r _
        rw [residueMass, sum_mul]
        apply sum_congr rfl
        intro m hm
        rw [(mem_filter.mp hm).2]
      _ = ∑ m ∈ range N, c m * z ^ (m % q) :=
        sum_fiberwise_of_maps_to (fun m _ => mem_range.mpr (Nat.mod_lt m hq)) _
      _ = _ := by
        apply sum_congr rfl
        intro m _
        have hpow : z ^ m = z ^ (m % q) := by
          conv_lhs => rw [← Nat.mod_add_div m q, pow_add, pow_mul, hzq, one_pow, mul_one]
        rw [hpow]
  calc
    _ = ∑ r ∈ range q, residueMass c N q r * z ^ r := hgroup.symm
    _ = _ := by
      simp only [centeredResidue, sub_mul, sum_sub_distrib, ← mul_sum,
        hzSum, mul_zero, sub_zero]

private noncomputable def cutoff (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊

private noncomputable def weight (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)

noncomputable def longCoeff (N m : ℕ) : ℂ :=
  ((∑ d ∈ m.divisors.filter (fun d => cutoff N < d), weight d : ℝ) : ℂ)

theorem longCoeff_norm_le {N m : ℕ} (hm : m < N) :
    ‖longCoeff N m‖ ≤ (m.divisors.card : ℝ) * Real.log (N : ℝ) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold longCoeff
  rw [Complex.norm_real]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ _, Real.log (N : ℝ) := by
      apply sum_le_sum
      intro d hd
      change ‖(ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)‖ ≤ _
      have hdvd := Nat.mem_divisors.mp (mem_filter.mp hd).1
      have hmpos := Nat.pos_of_ne_zero hdvd.2
      have hdpos := Nat.pos_of_dvd_of_pos hdvd.1 hmpos
      have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hdN := (Nat.le_of_dvd hmpos hdvd.1).trans hm.le
      have hlog := Real.log_le_log hdR (by exact_mod_cast hdN : (d : ℝ) ≤ N)
      have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hnonneg : 0 ≤ Real.log (d : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hμ hnonneg).trans (by simpa only [one_mul] using hlog)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (Real.log_nonneg hN)


theorem longCoeff_energy_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ m ∈ range N, ‖longCoeff N m‖ ^ 2) ≤ C * (N : ℝ) ^ (1 + ε) := by
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A, hA, hdiv⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound δ hδ
  refine ⟨(A / δ) ^ 2, by positivity, ?_⟩
  intro N
  by_cases hN : N = 0
  · have hpow : (1 + ε) ≠ 0 := by positivity
    simp [hN, Real.zero_rpow hpow]
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlog : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ / δ := by
    apply (le_div_iff₀ hδ).2
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos δ)
    rw [Real.log_rpow hNpos] at h
    linarith only [h]
  have hpoint (m : ℕ) (hm : m < N) : ‖longCoeff N m‖ ≤ (A / δ) * (N : ℝ) ^ (ε / 2) := by
    have hcard : (m.divisors.card : ℝ) ≤ A * (N : ℝ) ^ δ :=
      (hdiv m).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm.le) hδ.le) hA.le)
    calc
      _ ≤ (m.divisors.card : ℝ) * Real.log (N : ℝ) := longCoeff_norm_le hm
      _ ≤ (A * (N : ℝ) ^ δ) * ((N : ℝ) ^ δ / δ) :=
        mul_le_mul hcard hlog (Real.log_nonneg hNone) (by positivity)
      _ = _ := by
        rw [show ε / 2 = δ + δ by dsimp [δ]; ring, Real.rpow_add hNpos]
        ring
  have hpoint_sq (m : ℕ) (hm : m < N) :
      ‖longCoeff N m‖ ^ 2 ≤ (A / δ) ^ 2 * (N : ℝ) ^ ε := by
    calc
      _ ≤ ((A / δ) * (N : ℝ) ^ (ε / 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hpoint m hm) _
      _ = _ := by
        rw [mul_pow, pow_two ((N : ℝ) ^ (ε / 2)), ← Real.rpow_add hNpos,
          show ε / 2 + ε / 2 = ε by ring]
  calc
    _ ≤ ∑ _ ∈ range N, (A / δ) ^ 2 * (N : ℝ) ^ ε :=
      sum_le_sum (fun m hm => hpoint_sq m (mem_range.mp hm))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_range, Real.rpow_add hNpos, Real.rpow_one]
      ring

noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def sample (c : ℕ → ℂ) (N q a : ℕ) : ℂ :=
  ∑ m ∈ range N, c m * phase ((m : ℝ) * ((a : ℝ) / (q : ℝ)))

noncomputable def residueDiagonal (c : ℕ → ℂ) (N q : ℕ) : ℝ :=
  ∑ r ∈ range q, ‖centeredResidue c N q r‖ ^ 2

def primeBand (N : ℕ) : Finset ℕ :=
  (Icc 2 N.sqrt).filter (fun q => q.Prime ∧ N ≤ 4 * q ^ 2)

private theorem phase_mul_nat (x : ℝ) (k : ℕ) :
    phase ((k : ℝ) * x) = phase x ^ k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem primitive_phase {q a : ℕ} (hq : q.Prime) (ha : a.Coprime q) :
    IsPrimitiveRoot (phase ((a : ℝ) / q)) q := by
  unfold phase
  push_cast
  rw [show 2 * (Real.pi : ℂ) * ((a : ℂ) / q) * Complex.I =
    2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / q) by ring]
  exact Complex.isPrimitiveRoot_exp_of_coprime a q hq.ne_zero ha

private theorem centered_sum_zero (c : ℕ → ℂ) (N : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ r ∈ range q, centeredResidue c N q r) = 0 := by
  have hmass : (∑ r ∈ range q, residueMass c N q r) = ∑ m ∈ range N, c m :=
    sum_fiberwise_of_maps_to (fun m _ => mem_range.mpr (Nat.mod_lt m hq)) _
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold centeredResidue
  rw [sum_sub_distrib, hmass, sum_const, card_range, nsmul_eq_mul]
  field_simp [hqc]
  simp

private theorem centered_mode_eq_sample (c : ℕ → ℂ) (N : ℕ) {q a : ℕ}
    (hq : q.Prime) (ha : a.Coprime q) :
    (∑ r ∈ range q, centeredResidue c N q r * phase ((a : ℝ) * (r : ℝ) / q)) =
      sample c N q a := by
  let z := phase ((a : ℝ) / q)
  have hz : IsPrimitiveRoot z q := primitive_phase hq ha
  calc
    _ = ∑ r ∈ range q, centeredResidue c N q r * z ^ r := by
      apply sum_congr rfl
      intro r _
      rw [show (a : ℝ) * (r : ℝ) / (q : ℝ) = (r : ℝ) * ((a : ℝ) / q) by ring,
        phase_mul_nat]
    _ = ∑ m ∈ range N, c m * z ^ m :=
      (sum_eq_centered_residue_sum c hq.pos hz.pow_eq_one (hz.ne_one hq.one_lt)).symm
    _ = _ := by simp only [sample, phase_mul_nat, z]


theorem diagonal_eq_prime_modes (c : ℕ → ℂ) (N : ℕ) {q : ℕ} (hq : q.Prime) :
    (q : ℝ) * residueDiagonal c N q =
      ∑ a ∈ range q with a.Coprime q, ‖sample c N q a‖ ^ 2 := by
  have hp := Conjectures.Goldbach.DiscreteParseval q (centeredResidue c N q)
  change (∑ a ∈ range q,
    ‖∑ r ∈ range q, centeredResidue c N q r * phase ((a : ℝ) * (r : ℝ) / q)‖ ^ 2) =
      (q : ℝ) * residueDiagonal c N q at hp
  rw [← hp, sum_filter]
  apply sum_congr rfl
  intro a ha
  by_cases hca : a.Coprime q
  · rw [ite_eq_left hca, centered_mode_eq_sample c N hq hca]
  · have ha0 : a = 0 := by
      by_contra hne
      exact hca (hq.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) (mem_range.mp ha))).symm
    subst a
    rw [ite_eq_right hca]
    simp [phase, centered_sum_zero c N hq.pos]


theorem weighted_diagonal_le (c : ℕ → ℂ) (N Q : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≤ Q) :
    (∑ q ∈ P, (q : ℝ) * residueDiagonal c N q) ≤
      (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
  have hrange : Ico 0 N = range N := by
    ext m
    simp
  have hSieve :
      (∑ q ∈ Icc 1 Q, ∑ a ∈ range q with a.Coprime q, ‖sample c N q a‖ ^ 2) ≤
        (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
    simpa only [zero_add, hrange, sample, phase] using
      (Conjectures.Goldbach.AnalyticLargeSieve 0 N Q c)
  calc
    _ = ∑ q ∈ P, ∑ a ∈ range q with a.Coprime q, ‖sample c N q a‖ ^ 2 := by
      apply sum_congr rfl
      intro q hq
      exact diagonal_eq_prime_modes c N (hP q hq).1
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ a ∈ range q with a.Coprime q, ‖sample c N q a‖ ^ 2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨hqp, hqQ⟩ := hP q hq
        exact mem_Icc.mpr ⟨hqp.pos, hqQ⟩
      · intro q _ _
        exact sum_nonneg fun _ _ => sq_nonneg _
    _ ≤ _ := hSieve


theorem diagonal_le_sqrt_mul_coefficients (c : ℕ → ℂ) {N : ℕ} (hN : 0 < N) :
    (∑ q ∈ primeBand N, residueDiagonal c N q) ≤
      2 * (Real.pi + 1) * Real.sqrt (N : ℝ) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hSPos : 0 < Real.sqrt (N : ℝ) / 2 := div_pos (Real.sqrt_pos.2 hNR) (by norm_num)
  apply (mul_le_mul_iff_of_pos_left hSPos).mp
  calc
    _ ≤ ∑ q ∈ primeBand N, (q : ℝ) * residueDiagonal c N q := by
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      have hqN : (N : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by
        exact_mod_cast (mem_filter.mp hq).2.2
      have hqLower : Real.sqrt (N : ℝ) / 2 ≤ (q : ℝ) := by
        have hs : Real.sqrt (N : ℝ) ≤ 2 * (q : ℝ) :=
          Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
        linarith
      exact mul_le_mul_of_nonneg_right hqLower (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
      apply weighted_diagonal_le
      intro q hq
      exact ⟨(mem_filter.mp hq).2.1, (mem_Icc.mp (mem_filter.mp hq).1).2⟩
    _ ≤ ((Real.pi + 1) * (N : ℝ)) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
      have hsq : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
      exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = ((Real.pi + 1) * (Real.sqrt (N : ℝ)) ^ 2) * ∑ m ∈ range N, ‖c m‖ ^ 2 := by
      rw [Real.sq_sqrt hNR.le]
    _ = _ := by ring


theorem frozen_diagonal_eventually (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N →
      (∑ q ∈ primeBand N, residueDiagonal (longCoeff N) N q) ≤
        (N : ℝ) ^ (3 / 2 + ε) := by
  have he : 0 < ε / 2 := by positivity
  obtain ⟨C, hC, hCoeff⟩ := longCoeff_energy_le (ε / 2) he
  let K : ℝ := 2 * (Real.pi + 1) * C
  have hrpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hrpow.eventually_ge_atTop K)
  refine ⟨T, ?_⟩
  intro N hNT hN
  have hN0 : 0 < N := by omega
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN0
  calc
    _ ≤ 2 * (Real.pi + 1) * Real.sqrt (N : ℝ) * ∑ m ∈ range N, ‖longCoeff N m‖ ^ 2 :=
      diagonal_le_sqrt_mul_coefficients (longCoeff N) hN0
    _ ≤ 2 * (Real.pi + 1) * Real.sqrt (N : ℝ) * (C * (N : ℝ) ^ (1 + ε / 2)) :=
      mul_le_mul_of_nonneg_left (hCoeff N) (by positivity)
    _ = K * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 + ε / 2)) := by
      rw [Real.sqrt_eq_rpow]
      dsimp [K]
      ring
    _ = K * (N : ℝ) ^ (3 / 2 + ε / 2) := by
      rw [← Real.rpow_add hNReal]
      congr 2
      ring
    _ ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (3 / 2 + ε / 2) :=
      mul_le_mul_of_nonneg_right (hT N hNT) (Real.rpow_nonneg hNReal.le _)
    _ = _ := by
      rw [← Real.rpow_add hNReal]
      congr 1
      ring

end GoldbachShortCofactorDiagonalOfficialAux

theorem Conjectures.Cuts.Taske29664b1b23b8ad68f5ea5d2 :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x1) : ℝ) * Real.log (↑x1 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (2 / 3 : ℝ)⌋₊; have x3 : ℕ → ℕ → ℂ := fun (x3 x4 : ℕ) => (↑(∑ x5 ∈ x4.divisors with x2 x3 < x5, x1 x5) : ℂ); have x4 : ℕ → ℕ → ℕ → ℂ := fun (x4 x5 x6 : ℕ) => ∑ x7 ∈ Finset.range x4 with x7.mod x5 = x6, x3 x4 x7 - (∑ x7 ∈ Finset.range x4, x3 x4 x7) / (↑x5 : ℂ); ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∃ (x7 : ℕ), ∀ x8 ≥ x7, (2 : ℕ) ≤ x8 → ∑ x11 ∈ Finset.Icc (2 : ℕ) x8.sqrt with Nat.Prime x11 ∧ x8 ≤ (4 : ℕ) * x11 ^ (2 : ℕ), ∑ x12 ∈ Finset.range x11, ‖x4 x8 x11 x12‖ ^ (2 : ℕ) ≤ (↑x8 : ℝ) ^ ((3 / 2 : ℝ) + x5)) := by
  exact GoldbachShortCofactorDiagonalOfficialAux.frozen_diagonal_eventually
