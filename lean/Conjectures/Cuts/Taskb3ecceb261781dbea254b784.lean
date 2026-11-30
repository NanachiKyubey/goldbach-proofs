import Mathlib
import Conjectures.Goldbach.SkirtPairedAnnulusKernel

theorem Conjectures.Cuts.Taskb3ecceb261781dbea254b784 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); ∀ (x3 : ℕ), Even x3 → ∀ x5 ⊆ Set.Ioo (0 : ℝ) (1 : ℝ), MeasurableSet x5 → (∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x9 : ℝ | x9 + (1 / 2 : ℝ) ∈ x5} ∪ {x9 : ℝ | x9 - (1 / 2 : ℝ) ∈ x5}).indicator (fun (x9 : ℝ) => (∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x1 x10) * x2 (↑x10 * x9)) ^ (2 : ℕ) * x2 (-↑x3 * x9)) x8).re = (∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), x5.indicator (fun (x9 : ℝ) => (∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), ↑((-1 : ℝ) ^ (x10 + (1 : ℕ)) * x1 x10) * x2 (↑x10 * x9)) ^ (2 : ℕ) * x2 (-↑x3 * x9)) x8).re) := by
  dsimp only []
  intro n hn D hD_sub hD_meas
  let x1 : ℕ → ℝ := fun k => if Nat.Prime k then Real.log ↑k else (0 : ℝ)
  let x2 : ℝ → ℂ := fun t => Complex.exp (↑((2 : ℝ) * Real.pi * t) * Complex.I)
  let F : ℝ → ℂ := fun α =>
    (∑ k ∈ Finset.range (n + 1), ↑(x1 k) * x2 (↑k * α)) ^ 2 * x2 (-↑n * α)
  let G : ℝ → ℂ := fun β =>
    (∑ k ∈ Finset.range (n + 1), ↑((-1 : ℝ) ^ (k + 1) * x1 k) * x2 (↑k * β)) ^ 2 * x2 (-↑n * β)
  let Dshift : Set ℝ := {x : ℝ | x + (1 / 2 : ℝ) ∈ D} ∪ {x : ℝ | x - (1 / 2 : ℝ) ∈ D}
  have hx2_add : ∀ a b : ℝ, x2 (a + b) = x2 a * x2 b := by
    intro a b
    dsimp only [x2]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hx2_half_nat : ∀ k : ℕ, x2 ((k : ℝ) * (-(1 / 2 : ℝ))) = ((-1 : ℂ) ^ k) := by
    intro k
    have hmul : (2 : ℝ) * Real.pi * ((k : ℝ) * (-(1 / 2 : ℝ))) = (k : ℝ) * (-Real.pi) := by ring
    dsimp only [x2]
    rw [hmul]
    push_cast
    rw [show (k : ℂ) * -(Real.pi : ℂ) * Complex.I = (k : ℂ) * (-(Real.pi * Complex.I)) from by ring]
    rw [Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  have hx2_half_nat_pos : ∀ k : ℕ, x2 ((k : ℝ) * (1 / 2 : ℝ)) = ((-1 : ℂ) ^ k) := by
    intro k
    have hmul : (2 : ℝ) * Real.pi * ((k : ℝ) * (1 / 2 : ℝ)) = (k : ℝ) * Real.pi := by ring
    dsimp only [x2]
    rw [hmul]
    push_cast
    rw [show (k : ℂ) * (Real.pi : ℂ) * Complex.I = (k : ℂ) * (Real.pi * Complex.I) from by ring]
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hx2_even_half : ∀ s : ℝ, s = (1 / 2 : ℝ) ∨ s = -(1 / 2 : ℝ) → x2 (-↑n * s) = 1 := by
    intro s hs
    obtain ⟨m, rfl⟩ := hn
    have hpow : x2 (↑(m + m) * (-s)) = 1 := by
      rcases hs with rfl | rfl
      · have harg : (2 : ℝ) * Real.pi * (↑(m + m) * -(1 / 2 : ℝ)) = (m : ℝ) * (-2 * Real.pi) := by
          push_cast; ring
        dsimp only [x2]
        rw [harg]
        push_cast
        rw [show (m : ℂ) * (-2 * (Real.pi : ℂ)) * Complex.I = (m : ℂ) * (-(2 * Real.pi * Complex.I)) from by ring]
        rw [Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]
        simp
      · have harg : (2 : ℝ) * Real.pi * (↑(m + m) * -(-(1 / 2 : ℝ))) = (m : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        dsimp only [x2]
        rw [harg]
        push_cast
        rw [show (m : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) from by ring]
        rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]
        simp
    convert hpow using 2
    ring
  have hFG_shift : ∀ (x s : ℝ), (s = (1 / 2 : ℝ) ∨ s = -(1 / 2 : ℝ)) → F x = G (x + s) := by
    intro x s hs
    dsimp only [F, G]
    have hsum : (∑ k ∈ Finset.range (n + 1), ↑(x1 k) * x2 (↑k * x)) =
        -(∑ k ∈ Finset.range (n + 1), ↑((-1 : ℝ) ^ (k + 1) * x1 k) * x2 (↑k * (x + s))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      have harg1 : (k : ℝ) * x = (k : ℝ) * (x + s) + (k : ℝ) * (-s) := by ring
      rw [harg1, hx2_add]
      have hneg_s : x2 ((k : ℝ) * (-s)) = (-1 : ℂ) ^ k := by
        rcases hs with rfl | rfl
        · exact hx2_half_nat k
        · simpa using hx2_half_nat_pos k
      rw [hneg_s]
      push_cast
      rw [pow_succ]
      ring
    have hphase : x2 (-↑n * x) = x2 (-↑n * (x + s)) := by
      have harg2 : -↑n * x = -↑n * (x + s) + -↑n * (-s) := by ring
      rw [harg2, hx2_add]
      have hs' : -s = (1 / 2 : ℝ) ∨ -s = -(1 / 2 : ℝ) := by
        rcases hs with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (by ring)
      rw [hx2_even_half (-s) hs', mul_one]
    rw [hsum, neg_sq, hphase]
  have hF_cont : Continuous F := by
    dsimp only [F, x2]
    fun_prop
  have hG_cont : Continuous G := by
    dsimp only [G, x2]
    fun_prop
  have hDshift_meas : MeasurableSet Dshift := by
    refine MeasurableSet.union ?_ ?_
    · exact hD_meas.preimage (continuous_id.add continuous_const).measurable
    · exact hD_meas.preimage (continuous_id.sub continuous_const).measurable
  have hF_int : ∀ a b : ℝ, IntervalIntegrable (Dshift.indicator F) MeasureTheory.volume a b :=
    fun a b => ⟨(hF_cont.intervalIntegrable a b).1.indicator hDshift_meas,
      (hF_cont.intervalIntegrable a b).2.indicator hDshift_meas⟩
  have hG_int : ∀ a b : ℝ, IntervalIntegrable (D.indicator G) MeasureTheory.volume a b :=
    fun a b => ⟨(hG_cont.intervalIntegrable a b).1.indicator hD_meas,
      (hG_cont.intervalIntegrable a b).2.indicator hD_meas⟩
  have hI1 : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), Dshift.indicator F x) =
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), D.indicator G (x + (1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (1 / 2 : ℝ) :=
      MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with x hxne hx_ioc
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx_ioc
    have hx_lt : x < 1 / 2 := lt_of_le_of_ne hx_ioc.2 hxne
    have hx_pos : 0 < x := hx_ioc.1
    have hnot : x - (1 / 2 : ℝ) ∉ D := by
      intro hmem
      have h0 : 0 < x - (1 / 2 : ℝ) := (hD_sub hmem).1
      linarith
    have hmem_iff : x ∈ Dshift ↔ x + (1 / 2 : ℝ) ∈ D := by
      simp only [Dshift, Set.mem_union, Set.mem_ofPred_eq]
      exact or_iff_left hnot
    by_cases hmem : x + (1 / 2 : ℝ) ∈ D
    · have h1 : x ∈ Dshift := hmem_iff.mpr hmem
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem hmem]
      exact hFG_shift x (1 / 2 : ℝ) (Or.inl rfl)
    · have h1 : x ∉ Dshift := fun h => hmem (hmem_iff.mp h)
      simp only [Set.indicator, if_neg h1, if_neg hmem]
  have hI2 : (∫ x in (1 / 2 : ℝ)..(1 : ℝ), Dshift.indicator F x) =
      ∫ x in (1 / 2 : ℝ)..(1 : ℝ), D.indicator G (x - (1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (1 : ℝ) :=
      MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with x hxne hx_ioc
    rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx_ioc
    have hx_lt : x < 1 := lt_of_le_of_ne hx_ioc.2 hxne
    have hx_gt : 1 / 2 < x := hx_ioc.1
    have hnot : x + (1 / 2 : ℝ) ∉ D := by
      intro hmem
      have h1 : x + (1 / 2 : ℝ) < 1 := (hD_sub hmem).2
      linarith
    have hmem_iff : x ∈ Dshift ↔ x - (1 / 2 : ℝ) ∈ D := by
      simp only [Dshift, Set.mem_union, Set.mem_ofPred_eq]
      exact or_iff_right hnot
    by_cases hmem : x - (1 / 2 : ℝ) ∈ D
    · have h1 : x ∈ Dshift := hmem_iff.mpr hmem
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem hmem]
      simpa [sub_eq_add_neg] using hFG_shift x (-(1 / 2 : ℝ)) (Or.inr rfl)
    · have h1 : x ∉ Dshift := fun h => hmem (hmem_iff.mp h)
      simp only [Set.indicator, if_neg h1, if_neg hmem]
  have h_eq : (∫ x in (0 : ℝ)..(1 : ℝ), Dshift.indicator F x) =
      ∫ x in (0 : ℝ)..(1 : ℝ), D.indicator G x := by
    calc (∫ x in (0 : ℝ)..(1 : ℝ), Dshift.indicator F x)
        = (∫ x in (0 : ℝ)..(1 / 2 : ℝ), Dshift.indicator F x) +
          (∫ x in (1 / 2 : ℝ)..(1 : ℝ), Dshift.indicator F x) :=
          (intervalIntegral.integral_add_adjacent_intervals (hF_int 0 (1 / 2)) (hF_int (1 / 2) 1)).symm
      _ = (∫ x in (0 : ℝ)..(1 / 2 : ℝ), D.indicator G (x + (1 / 2 : ℝ))) +
          (∫ x in (1 / 2 : ℝ)..(1 : ℝ), D.indicator G (x - (1 / 2 : ℝ))) := by
          rw [hI1, hI2]
      _ = (∫ x in (1 / 2 : ℝ)..(1 : ℝ), D.indicator G x) +
          (∫ x in (0 : ℝ)..(1 / 2 : ℝ), D.indicator G x) := by
          rw [intervalIntegral.integral_comp_add_right (D.indicator G) (1 / 2 : ℝ),
              intervalIntegral.integral_comp_sub_right (D.indicator G) (1 / 2 : ℝ)]
          norm_num
      _ = (∫ x in (0 : ℝ)..(1 / 2 : ℝ), D.indicator G x) +
          (∫ x in (1 / 2 : ℝ)..(1 : ℝ), D.indicator G x) := add_comm _ _
      _ = ∫ x in (0 : ℝ)..(1 : ℝ), D.indicator G x :=
          intervalIntegral.integral_add_adjacent_intervals (hG_int 0 (1 / 2)) (hG_int (1 / 2) 1)
  exact congrArg Complex.re h_eq
