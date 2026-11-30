import Mathlib

-- Cut of L-goldbach-cut-16532aa2f1447a9534adc137 into minor-arc and major-arc exceptional bounds at P = floor((2X)^(2773/10000)).
-- child 1 zh: 在 N=2X 与 P=floor(N^(2773/10000)) 尺度下，对任意 c>0，[X/2, 2X) 中次弧积分绝对值达到 cX/log^2 X 的偶数个数至多为 C X^(37/50)。
-- child 1 en: Minor-arc bound at scale N = 2X, P = floor(N^(2773/10000)): for every c > 0, at most C X^(37/50) even m in [X/2, 2X) have |minor(m)| >= c X / log^2 X.
-- child 2 zh: 在 N=2X 与 P=floor(N^(2773/10000)) 尺度下，存在 c, C>0 使 [X/2, 2X) 中主弧积分实部低于 cX/log^2 X 的偶数个数至多为 C X^(37/50)。
-- child 2 en: Major-arc floor at scale N = 2X, P = floor(N^(2773/10000)): there exist c, C > 0 such that at most C X^(37/50) even m in [X/2, 2X) have major(m) < c X / log^2 X.

theorem Conjectures.Cuts.Cut17411c554a33be18ec3f71f5
    (h₁ : ∀ c : ℝ, 0 < c → ∃ (C : ℝ) (T : ℕ), 0 < C ∧ ∀ X ≥ T, Even X →
      let N := 2 * X
      let P := ⌊(N : ℝ) ^ (2773 / 10000 : ℝ)⌋₊
      let E (u : ℝ) := Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
      let A (t : ℝ) := Finset.sum ((Finset.Ioc ⌊(N : ℝ) / 1000000⌋₊ N).filter Nat.Prime) (fun p => E ((p : ℝ) * t))
      let arcs := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (N : ℝ))}
      (Nat.card {m : ℕ // X / 2 ≤ m ∧ m < 2 * X ∧ Even m ∧ c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) ≤ |(intervalIntegral (fun t => arcsᶜ.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re|} : ℝ) ≤ C * (X : ℝ) ^ (37 / 50 : ℝ))
    (h₂ : ∃ (c C : ℝ) (T : ℕ), 0 < c ∧ 0 < C ∧ ∀ X ≥ T, Even X →
      let N := 2 * X
      let P := ⌊(N : ℝ) ^ (2773 / 10000 : ℝ)⌋₊
      let E (u : ℝ) := Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
      let A (t : ℝ) := Finset.sum ((Finset.Ioc ⌊(N : ℝ) / 1000000⌋₊ N).filter Nat.Prime) (fun p => E ((p : ℝ) * t))
      let arcs := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (N : ℝ))}
      (Nat.card {m : ℕ // X / 2 ≤ m ∧ m < 2 * X ∧ Even m ∧ (intervalIntegral (fun t => arcs.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re < c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ)} : ℝ) ≤ C * (X : ℝ) ^ (37 / 50 : ℝ)) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ)) := by
  classical
  obtain ⟨c, C₂, T₂, hc, hC₂, hmaj⟩ := h₂
  obtain ⟨C₁, T₁, hC₁, hmin⟩ := h₁ (c / 2) (by linarith)
  refine ⟨c / 2, C₁ + C₂, by linarith, by linarith, max (max T₁ T₂) 2, ?_⟩
  intro X hX hEvenX
  have hXT₁ : T₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXT₂ : T₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  let N := 2 * X
  let Y := ⌊(N : ℝ) / 1000000⌋₊
  let P := ⌊(N : ℝ) ^ (2773 / 10000 : ℝ)⌋₊
  let iE := (Finset.Ioc Y N).filter Nat.Prime
  let E : ℝ → ℂ := fun u => Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
  let A : ℝ → ℂ := fun t => Finset.sum iE (fun p => E ((p : ℝ) * t))
  let arcs : Set ℝ := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (N : ℝ))}
  have hmeas : MeasurableSet arcs := by
    have heq : arcs = ⋃ (q : ℕ), ⋃ (a : ℕ),
        ⋃ (_ : 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q),
          {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (P : ℝ) / ((q : ℝ) * (N : ℝ))} := by
      ext t
      simp only [arcs, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
        exact ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
      · rintro ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨q, a, h1, h2, h3, h4, h5⟩
    rw [heq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => ?_
    exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
  have hcontE : Continuous E := by
    unfold E
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hcontA : Continuous A := by
    refine continuous_finsetSum iE fun p _ => hcontE.comp (continuous_const.mul continuous_id)
  have hEadd : ∀ x y : ℝ, E x * E y = E (x + y) := by
    intro x y
    unfold E
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfour : ∀ k : ℤ, intervalIntegral (fun t => E ((k : ℝ) * t)) (0 : ℝ) 1 MeasureTheory.volume = if k = 0 then 1 else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [E]
    · let c₀ : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
      have he : ∀ t : ℝ, E ((k : ℝ) * t) = Complex.exp (c₀ * (t : ℂ)) := by
        intro t
        unfold E c₀
        congr 1
        push_cast
        ring
      have hc₀ : c₀ ≠ 0 := by
        dsimp [c₀]
        exact mul_ne_zero (by exact_mod_cast hk)
          (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      simp_rw [he]
      rw [integral_exp_mul_complex hc₀]
      simp [hk, c₀, Complex.exp_int_mul_two_pi_mul_I]
  have hcount : ∀ m : ℕ,
      (intervalIntegral (fun t => arcs.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re +
      (intervalIntegral (fun t => arcsᶜ.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re ≤
      ({x2 ∈ Finset.Icc (2 : ℕ) m | Nat.Prime x2 ∧ Nat.Prime (m - x2)}.card : ℝ) := by
    intro m
    have hcontf : Continuous (fun t : ℝ => A t ^ 2 * E (-(m : ℝ) * t)) :=
      (hcontA.pow 2).mul (hcontE.comp (continuous_const.mul continuous_id))
    have hfint := hcontf.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1
    have hi₁ : IntervalIntegrable (fun t => arcs.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) MeasureTheory.volume 0 1 :=
      ⟨hfint.1.indicator hmeas, hfint.2.indicator hmeas⟩
    have hi₂ : IntervalIntegrable (fun t => arcsᶜ.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) MeasureTheory.volume 0 1 :=
      ⟨hfint.1.indicator hmeas.compl, hfint.2.indicator hmeas.compl⟩
    have hadd :
        intervalIntegral (fun t => arcs.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume +
        intervalIntegral (fun t => arcsᶜ.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => A t ^ 2 * E (-(m : ℝ) * t)) (0 : ℝ) 1 MeasureTheory.volume := by
      rw [← intervalIntegral.integral_add hi₁ hi₂]
      apply intervalIntegral.integral_congr
      intro t _
      by_cases ht : t ∈ arcs <;> simp [ht]
    rw [← Complex.add_re, hadd]
    have hexp : ∀ t : ℝ, A t ^ 2 * E (-(m : ℝ) * t) =
        Finset.sum iE (fun p => Finset.sum iE (fun q => E (((((p + q : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) * t))) := by
      intro t
      have hsq : A t ^ 2 = Finset.sum iE (fun p => Finset.sum iE (fun q => E ((p : ℝ) * t) * E ((q : ℝ) * t))) := by
        simp only [A, pow_two, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hsq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [hEadd, hEadd]
      congr 1
      push_cast
      ring
    have hint :
        intervalIntegral (fun t => A t ^ 2 * E (-(m : ℝ) * t)) (0 : ℝ) 1 MeasureTheory.volume =
        Finset.sum iE (fun p => Finset.sum iE (fun q => if p + q = m then (1 : ℂ) else 0)) := by
      simp_rw [hexp]
      have hterm : ∀ p q : ℕ, Continuous (fun t : ℝ => E (((((p + q : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) :=
        fun p q => hcontE.comp (continuous_const.mul continuous_id)
      rw [intervalIntegral.integral_finsetSum (fun p _ =>
        (continuous_finsetSum iE (fun q _ => hterm p q)).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl
      intro p _
      rw [intervalIntegral.integral_finsetSum (fun q _ => (hterm p q).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl
      intro q _
      have hz : ((p + q : ℕ) : ℤ) - (m : ℤ) = 0 ↔ p + q = m := by omega
      simpa only [Int.cast_sub, Int.cast_natCast, hz] using hfour (((p + q : ℕ) : ℤ) - (m : ℤ))
    rw [hint, Complex.re_sum]
    have hre : (Finset.sum iE (fun p => (Finset.sum iE (fun q => if p + q = m then (1 : ℂ) else 0)).re)) =
        ((iE.filter (fun p => p ≤ m ∧ m - p ∈ iE)).card : ℝ) := by
      simp_rw [Complex.re_sum]
      have hinner : ∀ p : ℕ,
          (Finset.sum iE (fun q => (if p + q = m then (1 : ℂ) else 0).re)) =
          if p ≤ m ∧ m - p ∈ iE then (1 : ℝ) else 0 := by
        intro p
        have hif : ∀ q : ℕ, (if p + q = m then (1 : ℂ) else 0).re = if p + q = m then (1 : ℝ) else 0 := by
          intro q
          split_ifs <;> simp
        simp_rw [hif]
        by_cases hp : p ≤ m ∧ m - p ∈ iE
        · simp only [hp]
          rw [Finset.sum_eq_single (m - p)]
          · simp [Nat.add_sub_of_le hp.1]
          · intro q _ hq
            have hne : p + q ≠ m := by omega
            simp [hne]
          · intro hnot
            exact False.elim (hnot hp.2)
        · simp only [hp]
          apply Finset.sum_eq_zero
          intro q hq
          have hne : p + q ≠ m := by
            intro he
            apply hp
            refine ⟨by omega, ?_⟩
            have hqm : q = m - p := by omega
            rwa [← hqm]
          simp [hne]
      simp_rw [hinner, Finset.sum_boole]
    rw [hre]
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨hpE, hpm, hmpE⟩ := Finset.mem_filter.mp hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hpE).2
    have hmp_prime : Nat.Prime (m - p) := (Finset.mem_filter.mp hmpE).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hpm⟩, hp_prime, hmp_prime⟩
  have hsub :
      {x8 ∈ Finset.Ico (X / 2) (2 * X) | Even x8 ∧
        ↑{x2 ∈ Finset.Icc (2 : ℕ) x8 | Nat.Prime x2 ∧ Nat.Prime (x8 - x2)}.card < (c / 2) * ↑X / Real.log ↑X ^ (2 : ℕ)} ⊆
      ((Finset.Ico (X / 2) (2 * X)).filter (fun m : ℕ => Even m ∧
        (intervalIntegral (fun t => arcs.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re < c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ))) ∪
      ((Finset.Ico (X / 2) (2 * X)).filter (fun m : ℕ => Even m ∧
        (c / 2) * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) ≤ |(intervalIntegral (fun t => arcsᶜ.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re|)) := by
    intro m hm
    obtain ⟨hmI, hmE, hmBad⟩ := Finset.mem_filter.mp hm
    by_cases hM : (intervalIntegral (fun t => arcs.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re < c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hmE, hM⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, hmE, ?_⟩)
      have hMle : c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) ≤
          (intervalIntegral (fun t => arcs.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re :=
        le_of_not_gt hM
      have hcm := hcount m
      have hhalf : c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) =
          (c / 2) * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) + (c / 2) * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) := by ring
      linarith [neg_le_abs (intervalIntegral (fun t => arcsᶜ.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re]
  have hcard :
      ({x8 ∈ Finset.Ico (X / 2) (2 * X) | Even x8 ∧
        ↑{x2 ∈ Finset.Icc (2 : ℕ) x8 | Nat.Prime x2 ∧ Nat.Prime (x8 - x2)}.card < (c / 2) * ↑X / Real.log ↑X ^ (2 : ℕ)}.card : ℝ) ≤
      (((Finset.Ico (X / 2) (2 * X)).filter (fun m : ℕ => Even m ∧
        (intervalIntegral (fun t => arcs.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re < c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ))).card : ℝ) +
      (((Finset.Ico (X / 2) (2 * X)).filter (fun m : ℕ => Even m ∧
        (c / 2) * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) ≤ |(intervalIntegral (fun t => arcsᶜ.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re|)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hnatcard : ∀ P : ℕ → Prop,
      Nat.card {m : ℕ // X / 2 ≤ m ∧ m < 2 * X ∧ P m} =
      ((Finset.Ico (X / 2) (2 * X)).filter P).card := by
    intro P
    let e : {m : ℕ // X / 2 ≤ m ∧ m < 2 * X ∧ P m} ≃
        {m : ℕ // m ∈ (Finset.Ico (X / 2) (2 * X)).filter P} :=
      Equiv.subtypeEquivRight fun m => by simp [Finset.mem_filter, Finset.mem_Ico, and_assoc]
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcard₀ :
      ({x8 ∈ Finset.Ico (X / 2) (2 * X) | Even x8 ∧
        ↑{x2 ∈ Finset.Icc (2 : ℕ) x8 | Nat.Prime x2 ∧ Nat.Prime (x8 - x2)}.card < (c / 2) * ↑X / Real.log ↑X ^ (2 : ℕ)}.card : ℝ) ≤
      (Nat.card {m : ℕ // X / 2 ≤ m ∧ m < 2 * X ∧ Even m ∧
        (intervalIntegral (fun t => arcs.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re < c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ)} : ℝ) +
      (Nat.card {m : ℕ // X / 2 ≤ m ∧ m < 2 * X ∧ Even m ∧
        (c / 2) * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) ≤ |(intervalIntegral (fun t => arcsᶜ.indicator (fun t => A t ^ 2 * E (-(m : ℝ) * t)) t) (0 : ℝ) 1 MeasureTheory.volume).re|} : ℝ) := by
    rw [hnatcard, hnatcard]
    convert hcard
  have hb₁ := hmin X hXT₁ hEvenX
  have hb₂ := hmaj X hXT₂ hEvenX
  dsimp only at hb₁ hb₂
  have hgoal :
      ({x8 ∈ Finset.Ico (X / 2) (2 * X) | Even x8 ∧
        ↑{x2 ∈ Finset.Icc (2 : ℕ) x8 | Nat.Prime x2 ∧ Nat.Prime (x8 - x2)}.card < (c / 2) * ↑X / Real.log ↑X ^ (2 : ℕ)}.card : ℝ) ≤
      (C₁ + C₂) * (X : ℝ) ^ (37 / 50 : ℝ) := by
    linarith
  convert hgoal
