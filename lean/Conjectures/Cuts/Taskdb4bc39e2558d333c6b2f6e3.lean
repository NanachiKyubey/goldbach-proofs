import Mathlib

open MeasureTheory

theorem Conjectures.Cuts.Taskdb4bc39e2558d333c6b2f6e3 :
    (∀ (x1 : ℕ),   have x2 : ℕ → ℝ := fun (x2 : ℕ) => if Nat.Prime x2 then Real.log (↑x2 : ℝ) else (0 : ℝ);   have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I);   have x4 : ℝ → ℂ := fun (x4 : ℝ) => ∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), (↑(x2 x5) : ℂ) * x3 ((↑x5 : ℝ) * x4);   have x5 : ℕ := Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ);   have x6 : ℕ := ⌊(↑x1 : ℝ) ^ (1 / 3 : ℝ)⌋₊;   have x7 : ℕ := (256 : ℕ) * x6 * x5;   have x8 : ℕ → ℝ → Set ℝ := fun (x8 : ℕ) (x9 : ℝ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x8 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ x9 / ((↑x11 : ℝ) * (↑x1 : ℝ))};   have x9 : Set ℝ := ((x8 x6 (↑x7 : ℝ) \ x8 x6 (↑x5 : ℝ)) \ (x8 x5 (↑x7 : ℝ) \ x8 x5 (↑x5 : ℝ))) \ x8 x6 ((↑x5 : ℝ) * (↑x1 : ℝ) ^ (1 / 6 : ℝ));   ‖∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), x9.indicator (fun (x11 : ℝ) => x4 x11 ^ (2 : ℕ) * x3 (-(↑x1 : ℝ) * x11)) x10‖ = (2 : ℝ) * |(∫ (x10 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), x9.indicator (fun (x11 : ℝ) => x4 x11 ^ (2 : ℕ) * x3 (-(↑x1 : ℝ) * x11)) x10).re|) := by
  change (∀ (n : ℕ), let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ); let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I); let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (n + (1 : ℕ)), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t); let L : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ); let B : ℕ := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊; let H : ℕ := (256 : ℕ) * B * L; let arc : ℕ → ℝ → Set ℝ := fun Q W => {t : ℝ | ∃ (q a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (↑a : ℝ) / (↑q : ℝ)| ≤ W / ((↑q : ℝ) * (↑n : ℝ))}; let shell : Set ℝ := ((arc B (↑H : ℝ) \ arc B (↑L : ℝ)) \ (arc L (↑H : ℝ) \ arc L (↑L : ℝ))) \ arc B ((↑L : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ)); ‖∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), shell.indicator (fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)) t‖ = (2 : ℝ) * |(∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), shell.indicator (fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)) t).re|)
  classical
  intro n
  dsimp only
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ)
  let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I)
  let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (n + 1), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t)
  let L : ℕ := Nat.log 2 (n + 2) ^ 2
  let B : ℕ := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let H : ℕ := 256 * B * L
  let arc : ℕ → ℝ → Set ℝ := fun Q W => {t : ℝ | ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (↑a : ℝ) / (↑q : ℝ)| ≤ W / ((↑q : ℝ) * (↑n : ℝ))}
  let A : Set ℝ := ((arc B (↑H : ℝ) \ arc B (↑L : ℝ)) \ (arc L (↑H : ℝ) \ arc L (↑L : ℝ))) \
    arc B ((↑L : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ))
  let f : ℝ → ℂ := fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)
  let g : ℝ → ℂ := A.indicator f
  change ‖∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), g t‖ = (2 : ℝ) * |(∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), g t).re|
  have harc_meas : ∀ (Q : ℕ) (W : ℝ), MeasurableSet (arc Q W) := by
    intro Q W
    change MeasurableSet {t : ℝ | ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (↑a : ℝ) / (↑q : ℝ)| ≤ W / ((↑q : ℝ) * (↑n : ℝ))}
    simp only [Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)))
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hA_meas : MeasurableSet A :=
    (((harc_meas B (↑H : ℝ)).diff (harc_meas B (↑L : ℝ))).diff
      ((harc_meas L (↑H : ℝ)).diff (harc_meas L (↑L : ℝ)))).diff
      (harc_meas B ((↑L : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ)))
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
  have harc_refl : ∀ (Q : ℕ) (W : ℝ) (y : ℝ), y ∈ arc Q W → 1 - y ∈ arc Q W := by
    rintro Q W y ⟨q, a, hq1, hqQ, haq, hcop, habs⟩
    refine ⟨q, q - a, hq1, hqQ, Nat.sub_le q a, hcop_sub haq hcop, ?_⟩
    have hq_ne : (↑q : ℝ) ≠ 0 := by positivity
    have hdiff : (1 : ℝ) - y - (↑(q - a) : ℝ) / (↑q : ℝ) = -(y - (↑a : ℝ) / (↑q : ℝ)) := by
      rw [Nat.cast_sub haq]
      field_simp [hq_ne]
      ring
    rw [hdiff, abs_neg]
    exact habs
  have harc_symm : ∀ (Q : ℕ) (W : ℝ) (t : ℝ), (1 - t ∈ arc Q W) ↔ (t ∈ arc Q W) := by
    intro Q W t
    constructor
    · intro h1t
      have h2 := harc_refl Q W (1 - t) h1t
      ring_nf at h2
      exact h2
    · exact harc_refl Q W t
  have hA_symm : ∀ (t : ℝ), (1 - t ∈ A) ↔ (t ∈ A) := by
    intro t
    simp only [A, Set.mem_diff, harc_symm]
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
  have hz : ∀ (z : ℂ), z + (starRingEnd ℂ) z = (((2 : ℝ) * z.re : ℝ) : ℂ) := by
    intro z
    apply Complex.ext
    · simp [two_mul]
    · simp
  rw [hsplit, hsub_int, hz, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
