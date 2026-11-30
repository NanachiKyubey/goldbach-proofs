import Mathlib

open Finset MeasureTheory

-- child 1 zh: 在冻结弧带内，控制同时落在立方根分母粗弧内的平方误差。这些点位于低分母弧的加宽尾部。
-- child 1 en: Bound the squared error on the part of the frozen annulus lying in expanded arcs with denominators at most the cube-root cutoff.
-- child 2 zh: 在冻结弧带内，控制避开所有低分母粗弧的平方误差。该部分只由超过立方根截断的有理中心覆盖。
-- child 2 en: Bound the squared error on the part of the frozen annulus outside every expanded low-denominator arc, covered only by centers above the cube-root cutoff.

theorem Conjectures.Cuts.Cutf44c2d78d84db5ff7488a04b
    (low : by classical exact
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        let L := Nat.log 2 (n + 2)
        let Q := ⌊Real.sqrt (n : ℝ) / (L : ℝ) ^ 4⌋₊
        let R := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
        let A := fun (B q a : ℕ) => {t : ℝ | |t - (a : ℝ) / q| ≤
          ((256 * B * L ^ 2 : ℕ) : ℝ) / ((q : ℝ) * n)}
        let U := fun (B D : ℕ) => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧ a.Coprime q ∧ t ∈ A B q a}
        let F := Set.Ioc (0 : ℝ) 1 ∩ (U Q Q \ U R R)
        let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
        let M := fun t : ℝ => ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.range (q + 1) with a.Coprime q,
          (A Q q a).indicator (fun u =>
            (((ArithmeticFunction.moebius : ℕ → ℤ) q : ℤ) : ℂ) / (q.totient : ℂ) *
              ∑ k ∈ Finset.range (n + 1), E ((k : ℝ) * (u - (a : ℝ) / q))) t
        let S := fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
          ((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ) : ℂ) * E ((k : ℝ) * t)
        ∫ t in (F ∩ U Q (min Q R)), ‖S t - M t‖ ^ (2 : ℕ) ≤ ε * (n : ℝ) / max 1 (Real.log (n : ℝ)))
    (high : by classical exact
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        let L := Nat.log 2 (n + 2)
        let Q := ⌊Real.sqrt (n : ℝ) / (L : ℝ) ^ 4⌋₊
        let R := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
        let A := fun (B q a : ℕ) => {t : ℝ | |t - (a : ℝ) / q| ≤
          ((256 * B * L ^ 2 : ℕ) : ℝ) / ((q : ℝ) * n)}
        let U := fun (B D : ℕ) => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧ a.Coprime q ∧ t ∈ A B q a}
        let F := Set.Ioc (0 : ℝ) 1 ∩ (U Q Q \ U R R)
        let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
        let M := fun t : ℝ => ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.range (q + 1) with a.Coprime q,
          (A Q q a).indicator (fun u =>
            (((ArithmeticFunction.moebius : ℕ → ℤ) q : ℤ) : ℂ) / (q.totient : ℂ) *
              ∑ k ∈ Finset.range (n + 1), E ((k : ℝ) * (u - (a : ℝ) / q))) t
        let S := fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
          ((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ) : ℂ) * E ((k : ℝ) * t)
        ∫ t in (F \ U Q (min Q R)), ‖S t - M t‖ ^ (2 : ℕ) ≤ ε * (n : ℝ) / max 1 (Real.log (n : ℝ))) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));             have x8 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;             have x9 : ℕ → ℕ → ℕ → Set ℝ := fun (x9 x10 x11 : ℕ) => {x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑((256 : ℕ) * x9 * x7 ^ (2 : ℕ)) : ℝ) / ((↑x10 : ℝ) * (↑x4 : ℝ))};             have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ x11 ∈ x9 x10 x12 x13};             have x11 : Set ℝ := Set.Ioc (0 : ℝ) (1 : ℝ) ∩ (x10 x8 \ x10 ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊);             have x12 : ℝ → ℂ := fun (x12 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x12) : ℂ) * Complex.I);             have x13 : ℝ → ℂ := fun (x13 : ℝ) => ∑ x14 ∈ Finset.Icc (1 : ℕ) x8, ∑ x15 ∈ Finset.range (x14 + (1 : ℕ)) with x15.Coprime x14, (x9 x8 x14 x15).indicator (fun (x16 : ℝ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x14) : ℂ) / (↑x14.totient : ℂ) * ∑ x17 ∈ Finset.range (x4 + (1 : ℕ)), x12 ((↑x17 : ℝ) * (x16 - (↑x15 : ℝ) / (↑x14 : ℝ)))) x13;             have x14 : ℝ → ℂ := fun (x14 : ℝ) => ∑ x15 ∈ Finset.range (x4 + (1 : ℕ)), (↑(if Nat.Prime x15 then Real.log (↑x15 : ℝ) else (0 : ℝ)) : ℂ) * x12 ((↑x15 : ℝ) * x14);             ∫ (x15 : ℝ) in x11, ‖x14 x15 - x13 x15‖ ^ (2 : ℕ) ≤ x1 * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ))) := by
  classical
  intro ε hε
  obtain ⟨Nlo, hlo⟩ := low (ε / 2) (by positivity)
  obtain ⟨Nhi, hhi⟩ := high (ε / 2) (by positivity)
  refine ⟨max Nlo Nhi, ?_⟩
  intro n hn heven _L Q arc _family ann phase model primeSum
  let R := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let wideLow := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ min Q R ∧ a ≤ q ∧
    a.Coprime q ∧ t ∈ arc Q q a}
  let error : ℝ → ℝ := fun t => ‖primeSum t - model t‖ ^ (2 : ℕ)
  have hArc (B q a : ℕ) : MeasurableSet (arc B q a) := by
    apply IsClosed.measurableSet
    exact isClosed_le (by fun_prop) continuous_const
  have hFamily (B D : ℕ) : MeasurableSet
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧ a.Coprime q ∧ t ∈ arc B q a} := by
    have hCover : {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧ a.Coprime q ∧ t ∈ arc B q a} =
        ⋃ q : ℕ, ⋃ a : ℕ, ⋃ (_ : 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧ a.Coprime q), arc B q a := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, a, hq, hqD, ha, hcop, ht⟩
        exact ⟨q, a, ⟨hq, hqD, ha, hcop⟩, ht⟩
      · rintro ⟨q, a, ⟨hq, hqD, ha, hcop⟩, ht⟩
        exact ⟨q, a, hq, hqD, ha, hcop, ht⟩
    rw [hCover]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a =>
      MeasurableSet.iUnion fun _ => hArc B q a
  have hWide : MeasurableSet wideLow := hFamily Q (min Q R)
  have hAnn : MeasurableSet ann := measurableSet_Ioc.inter ((hFamily Q Q).diff (hFamily R R))
  let coefficient : ℕ → ℂ := fun q =>
    (((ArithmeticFunction.moebius : ℕ → ℤ) q : ℤ) : ℂ) / (q.totient : ℂ)
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  have hPhaseContinuous : Continuous phase := by dsimp [phase]; fun_prop
  have hPrimeContinuous : Continuous primeSum := by
    change Continuous (fun t : ℝ => ∑ k ∈ range (n + 1), (w k : ℂ) * phase ((k : ℝ) * t))
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (hPhaseContinuous.comp (by fun_prop))
  have hModelMeasurable : Measurable model := by
    change Measurable (fun t : ℝ => ∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (arc Q q a).indicator (fun u => coefficient q *
        ∑ k ∈ range (n + 1), phase ((k : ℝ) * (u - (a : ℝ) / q))) t)
    apply Finset.measurable_fun_sum
    intro q _
    apply Finset.measurable_fun_sum
    intro a _
    apply Measurable.indicator _ (hArc Q q a)
    exact (continuous_const.mul (continuous_finsetSum _ fun k _ => hPhaseContinuous.comp (by fun_prop))).measurable
  have hErrorMeasurable : Measurable error :=
    ((hPrimeContinuous.measurable.sub hModelMeasurable).norm).pow_const 2
  have hPhaseNorm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let pBound : ℝ := ∑ k ∈ range (n + 1), ‖(w k : ℂ)‖
  let mBound : ℝ := ∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
    ‖coefficient q‖ * (n + 1 : ℝ)
  have hPrimeBound (t : ℝ) : ‖primeSum t‖ ≤ pBound := by
    change ‖∑ k ∈ range (n + 1), (w k : ℂ) * phase ((k : ℝ) * t)‖ ≤ _
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    simp [hPhaseNorm]
  have hModelBound (t : ℝ) : ‖model t‖ ≤ mBound := by
    change ‖∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (arc Q q a).indicator (fun u => coefficient q *
        ∑ k ∈ range (n + 1), phase ((k : ℝ) * (u - (a : ℝ) / q))) t‖ ≤ _
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    by_cases ht : t ∈ arc Q q a
    · rw [Set.indicator_of_mem ht, norm_mul]
      gcongr
      exact (norm_sum_le _ _).trans_eq (by simp [hPhaseNorm])
    · rw [Set.indicator_of_notMem ht, norm_zero]
      positivity
  have hIntegrable : IntegrableOn error (Set.Ioc (0 : ℝ) 1) := by
    apply Integrable.mono' (g := fun _ : ℝ => (pBound + mBound) ^ 2) (integrable_const _)
      hErrorMeasurable.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_sub_le _ _).trans (add_le_add (hPrimeBound t) (hModelBound t))
  have hLow : (∫ t in (ann ∩ wideLow), error t) ≤
      (ε / 2) * (n : ℝ) / max 1 (Real.log (n : ℝ)) :=
    hlo n ((le_max_left Nlo Nhi).trans hn) heven
  have hHigh : (∫ t in (ann \ wideLow), error t) ≤
      (ε / 2) * (n : ℝ) / max 1 (Real.log (n : ℝ)) :=
    hhi n ((le_max_right Nlo Nhi).trans hn) heven
  have hSplit : (ann ∩ wideLow) ∪ (ann \ wideLow) = ann := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    by_cases ht : t ∈ wideLow <;> simp [ht]
  have hDisjoint : Disjoint (ann ∩ wideLow) (ann \ wideLow) := by
    exact Set.disjoint_left.mpr fun _ hl hh => hh.2 hl.2
  have hInInterval : ann ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
  change (∫ t in ann, error t) ≤ _
  rw [← hSplit, setIntegral_union hDisjoint (hAnn.diff hWide)
    (hIntegrable.mono_set (Set.inter_subset_left.trans hInInterval))
    (hIntegrable.mono_set (Set.sdiff_subset.trans hInInterval))]
  calc
    _ ≤ (ε / 2) * (n : ℝ) / max 1 (Real.log (n : ℝ)) +
        (ε / 2) * (n : ℝ) / max 1 (Real.log (n : ℝ)) := add_le_add hLow hHigh
    _ = _ := by ring
