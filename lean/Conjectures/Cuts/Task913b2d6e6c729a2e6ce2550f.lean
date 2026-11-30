import Mathlib

open MeasureTheory

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Task913b2d6e6c729a2e6ce2550f :
    (∀ (x1 : ℕ),   have x2 : ℕ → ℝ := fun (x2 : ℕ) => if Nat.Prime x2 then Real.log (↑x2 : ℝ) else (0 : ℝ);   have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I);   have x4 : ℝ → ℂ := fun (x4 : ℝ) => ∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), (↑(x2 x5) : ℂ) * x3 ((↑x5 : ℝ) * x4);   have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑((256 : ℕ) * x5 * Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x7 : ℝ) * (↑x1 : ℝ))};   have x6 : Set ℝ := x5 ⌊(↑x1 : ℝ) ^ (1 / 3 : ℝ)⌋₊;   have x7 : Set ℝ := x5 ⌊√(↑x1 : ℝ) / (↑(Nat.log (2 : ℕ) (x1 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊;   (∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 \ x6).indicator (fun (x9 : ℝ) => x4 x9 ^ (2 : ℕ) * x3 (-(↑x1 : ℝ) * x9)) x8).re = (2 : ℝ) * (∫ (x8 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), (x7 \ x6).indicator (fun (x9 : ℝ) => x4 x9 ^ (2 : ℕ) * x3 (-(↑x1 : ℝ) * x9)) x8).re) := by
  change (∀ (n : ℕ), let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ); let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I); let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (n + (1 : ℕ)), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t); let M : ℕ → Set ℝ := fun B => {t : ℝ | ∃ (q a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧ |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑((256 : ℕ) * B * Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}; let M6 : Set ℝ := M ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊; let M7 : Set ℝ := M ⌊√(↑n : ℝ) / (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊; (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), (M7 \ M6).indicator (fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)) t).re = (2 : ℝ) * (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), (M7 \ M6).indicator (fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)) t).re)
  classical
  intro n
  dsimp only
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ)
  let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I)
  let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (n + 1), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t)
  let L2 : ℕ := Nat.log 2 (n + 2) ^ 2
  let M : ℕ → Set ℝ := fun B => {t : ℝ | ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑(256 * B * L2) : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}
  let B6 : ℕ := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let B7 : ℕ := ⌊√(↑n : ℝ) / (↑(Nat.log 2 (n + 2)) : ℝ) ^ (4 : ℕ)⌋₊
  let A : Set ℝ := M B7 \ M B6
  let f : ℝ → ℂ := fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)
  let g : ℝ → ℂ := A.indicator f
  change (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), g t).re = (2 : ℝ) * (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), g t).re
  have hM_meas_any : ∀ (B : ℕ), MeasurableSet (M B) := by
    intro B
    change MeasurableSet {t : ℝ | ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑(256 * B * L2) : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}
    simp only [Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)))
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hA_meas : MeasurableSet A := (hM_meas_any B7).diff (hM_meas_any B6)
  have hf_cont : Continuous f := by
    dsimp only [f, S, phase]
    fun_prop
  have hg_int : ∀ (a b : ℝ), IntervalIntegrable g volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    exact (hf_cont.intervalIntegrable (μ := volume) a b).def'.indicator hA_meas
  have hcop_sub : ∀ {q a : ℕ}, a ≤ q → a.Coprime q → (q - a).Coprime q := by
    intro q a haq hc
    rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
    apply Nat.eq_one_of_dvd_one
    rw [← hc]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (q - a) q)
    obtain ⟨k1, hk1⟩ := Nat.gcd_dvd_left (q - a) q
    obtain ⟨k2, hk2⟩ := Nat.gcd_dvd_right (q - a) q
    refine ⟨k2 - k1, ?_⟩
    rw [Nat.mul_sub]
    omega
  have hM_refl : ∀ (B : ℕ) (y : ℝ), y ∈ M B → 1 - y ∈ M B := by
    rintro B y ⟨q, a, hq1, hqB, haq, hcop, habs⟩
    refine ⟨q, q - a, hq1, hqB, Nat.sub_le q a, hcop_sub haq hcop, ?_⟩
    have hq_ne : (↑q : ℝ) ≠ 0 := by positivity
    have hdiff : (1 : ℝ) - y - (↑(q - a) : ℝ) / (↑q : ℝ) = -(y - (↑a : ℝ) / (↑q : ℝ)) := by
      rw [Nat.cast_sub haq]
      field_simp [hq_ne]
      ring
    rw [hdiff, abs_neg]
    exact habs
  have hM_symm : ∀ (B : ℕ) (t : ℝ), (1 - t ∈ M B) ↔ (t ∈ M B) := by
    intro B t
    constructor
    · intro h1t
      have h2 := hM_refl B (1 - t) h1t
      ring_nf at h2
      exact h2
    · exact hM_refl B t
  have hA_symm : ∀ (t : ℝ), (1 - t ∈ A) ↔ (t ∈ A) := by
    intro t
    simp only [A, Set.mem_diff, hM_symm B7 t, hM_symm B6 t]
  have hphase_refl : ∀ (m : ℤ) (t : ℝ),
      phase ((↑m : ℝ) * (1 - t)) = (starRingEnd ℂ) (phase ((↑m : ℝ) * t)) := by
    intro m t
    dsimp only [phase]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have harg : (↑((2 : ℝ) * Real.pi * ((↑m : ℝ) * (1 - t))) : ℂ) * Complex.I =
        (m : ℂ) * ((2 : ℂ) * ↑Real.pi * Complex.I) +
        (↑((2 : ℝ) * Real.pi * ((↑m : ℝ) * t)) : ℂ) * (-Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hS_refl : ∀ (t : ℝ), S (1 - t) = (starRingEnd ℂ) (S t) := by
    intro t
    dsimp only [S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    simpa using hphase_refl (k : ℤ) t
  have hg_conj : ∀ (t : ℝ), g (1 - t) = (starRingEnd ℂ) (g t) := by
    intro t
    by_cases ht : t ∈ A
    · have ht1 : 1 - t ∈ A := (hA_symm t).mpr ht
      simp only [g, Set.indicator_of_mem ht, Set.indicator_of_mem ht1, f]
      rw [hS_refl t]
      have hp := hphase_refl (-(n : ℤ)) t
      push_cast at hp
      rw [hp, ← map_pow, ← map_mul]
    · have ht1 : 1 - t ∉ A := fun h => ht ((hA_symm t).mp h)
      simp [g, Set.indicator, ht, ht1]
  have hsplit : (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), g t) =
      (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), g t) + (∫ (t : ℝ) in (1 / 2 : ℝ)..(1 : ℝ), g t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (1 / 2)) (hg_int (1 / 2) 1)).symm
  have hsub_int : (∫ (t : ℝ) in (1 / 2 : ℝ)..(1 : ℝ), g t) =
      (starRingEnd ℂ) (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), g t) := by
    have hcomp := intervalIntegral.integral_comp_sub_left g (1 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    have ha1 : (1 : ℝ) - (1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
    have hb1 : (1 : ℝ) - (0 : ℝ) = (1 : ℝ) := by norm_num
    rw [ha1, hb1] at hcomp
    rw [← hcomp]
    simp_rw [hg_conj]
    unfold intervalIntegral
    simp only [integral_conj, map_sub]
  rw [hsplit, hsub_int, Complex.add_re, Complex.conj_re]
  ring
