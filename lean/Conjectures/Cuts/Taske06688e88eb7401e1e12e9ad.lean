import Mathlib

open MeasureTheory

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Taske06688e88eb7401e1e12e9ad :
    (∀ (x1 : ℕ),   have x2 : ℕ → ℝ := fun (x2 : ℕ) => if x1 ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * x1 ∧ Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ);   have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x3) * Complex.I);   have x4 : ℕ := Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ);   have x5 : Set ℝ := {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑x4 / (↑x6 * ↑x1)};   have x6 : ℝ → ℂ := fun (x6 : ℝ) => (∑ x7 ∈ Finset.range (x1 + (1 : ℕ)), ↑(x2 x7) * x3 (↑x7 * x6)) ^ (2 : ℕ) * x3 (-↑x1 * x6);   (intervalIntegral (x5ᶜ.indicator x6) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re = (2 : ℝ) * (intervalIntegral (x5ᶜ.indicator x6) (0 : ℝ) (1 / 2 : ℝ) MeasureTheory.MeasureSpace.volume).re) := by
  change (∀ (n : ℕ), let w : ℕ → ℝ := fun k => if n ≤ (3 : ℕ) * k ∧ (3 : ℕ) * k ≤ (2 : ℕ) * n ∧ Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ); let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I); let L : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ); let M : Set ℝ := {t : ℝ | ∃ (q a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ L ∧ a ≤ q ∧ a.Coprime q ∧ |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑L : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}; let F : ℝ → ℂ := fun t => (∑ k ∈ Finset.range (n + (1 : ℕ)), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t)) ^ (2 : ℕ) * phase (-(↑n : ℝ) * t); (intervalIntegral (Mᶜ.indicator F) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re = (2 : ℝ) * (intervalIntegral (Mᶜ.indicator F) (0 : ℝ) (1 / 2 : ℝ) MeasureTheory.MeasureSpace.volume).re)
  classical
  intro n
  dsimp only
  let w : ℕ → ℝ := fun k => if n ≤ 3 * k ∧ 3 * k ≤ 2 * n ∧ Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ)
  let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I)
  let L : ℕ := Nat.log 2 (n + 2) ^ 2
  let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (n + 1), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t)
  let M : Set ℝ := {t : ℝ | ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ L ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑L : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}
  let f : ℝ → ℂ := fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)
  let g : ℝ → ℂ := Mᶜ.indicator f
  change (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), g t).re = (2 : ℝ) * (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), g t).re
  have hM_meas : MeasurableSet Mᶜ := by
    apply MeasurableSet.compl
    change MeasurableSet {t : ℝ | ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ L ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑L : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}
    simp only [Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)))
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hf_cont : Continuous f := by
    dsimp only [f, S, phase]
    fun_prop
  have hg_int : ∀ (a b : ℝ), IntervalIntegrable g volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    exact (hf_cont.intervalIntegrable (μ := volume) a b).def'.indicator hM_meas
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
  have hM_refl : ∀ (y : ℝ), y ∈ M → 1 - y ∈ M := by
    rintro y ⟨q, a, hq1, hqL, haq, hcop, habs⟩
    refine ⟨q, q - a, hq1, hqL, Nat.sub_le q a, hcop_sub haq hcop, ?_⟩
    have hq_ne : (↑q : ℝ) ≠ 0 := by positivity
    have hdiff : (1 : ℝ) - y - (↑(q - a) : ℝ) / (↑q : ℝ) = -(y - (↑a : ℝ) / (↑q : ℝ)) := by
      rw [Nat.cast_sub haq]
      field_simp [hq_ne]
      ring
    rw [hdiff, abs_neg]
    exact habs
  have hMc_symm : ∀ (t : ℝ), (1 - t ∈ Mᶜ) ↔ (t ∈ Mᶜ) := by
    intro t
    simp only [Set.mem_compl_iff]
    constructor
    · intro h ht
      exact h (hM_refl t ht)
    · intro h h1t
      apply h
      have h2 := hM_refl (1 - t) h1t
      ring_nf at h2
      exact h2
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
    by_cases ht : t ∈ Mᶜ
    · have ht1 : 1 - t ∈ Mᶜ := (hMc_symm t).mpr ht
      simp only [g, Set.indicator_of_mem ht, Set.indicator_of_mem ht1, f]
      rw [hS_refl t]
      have hp := hphase_refl (-(n : ℤ)) t
      push_cast at hp
      rw [hp, ← map_pow, ← map_mul]
    · have ht1 : 1 - t ∉ Mᶜ := fun h => ht ((hMc_symm t).mp h)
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
