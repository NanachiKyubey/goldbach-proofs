import Mathlib

theorem Conjectures.Cuts.Task39b1f12853c8fb183f9b5a49 : (∀ (x1 : ℕ),   have x2 : Finset ℕ := {x2 ∈ Finset.range (x1 + (1 : ℕ)) | x1 ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * x1};   have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x3) * Complex.I);   have x4 : ℝ → ℂ := fun (x4 : ℝ) => ∑ x5 ∈ x2, ↑(ArithmeticFunction.vonMangoldt x5) * x3 (↑x5 * x4);   have x5 : ℕ := ⌊Real.log ↑x1 ^ (2 : ℕ)⌋₊;   have x6 : ℝ := Real.log ↑x1 ^ (2 : ℕ) / ↑x1;   have x7 : Set ℝ := ⋃ x7 ∈ Finset.Icc (1 : ℕ) x5, ⋃ x9 ∈ {x10 ∈ Finset.range (x7 + (1 : ℕ)) | x10.Coprime x7}, Set.Icc (↑x9 / ↑x7 - x6) (↑x9 / ↑x7 + x6);   (∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), x4 x8 ^ (2 : ℕ) * x3 (-↑x1 * x8)).re = (∫ (x8 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ x7, (x4 x8 ^ (2 : ℕ) * x3 (-↑x1 * x8)).re) + ∫ (x8 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ x7ᶜ, (x4 x8 ^ (2 : ℕ) * x3 (-↑x1 * x8)).re) := by
  intro N
  dsimp only
  let W : Finset ℕ := (Finset.range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
  let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S : ℝ → ℂ := fun t => ∑ p ∈ W, (ArithmeticFunction.vonMangoldt p : ℂ) * E ((p : ℝ) * t)
  let Q : ℕ := Nat.floor (Real.log (N : ℝ) ^ 2)
  let δ : ℝ := Real.log (N : ℝ) ^ 2 / (N : ℝ)
  let M : Set ℝ :=
    ⋃ q ∈ Finset.Icc 1 Q,
      ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ)
  let f : ℝ → ℂ := fun t => S t ^ 2 * E (-(N : ℝ) * t)
  change (∫ t in (0 : ℝ)..1, f t).re =
    (∫ t in Set.Ioc (0 : ℝ) 1 ∩ M, (f t).re) +
    (∫ t in Set.Ioc (0 : ℝ) 1 ∩ Mᶜ, (f t).re)
  have hf_cont : Continuous f := by
    dsimp only [f, S, E]
    fun_prop
  have hf_int : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) 1 :=
    hf_cont.intervalIntegrable _ _
  have hre : (∫ t in (0 : ℝ)..1, f t).re = ∫ t in (0 : ℝ)..1, (f t).re := by
    simpa [Complex.reCLM_apply] using
      (Complex.reCLM.intervalIntegral_comp_comm hf_int).symm
  rw [hre, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hM_meas : MeasurableSet M := by
    dsimp only [M]
    refine MeasurableSet.biUnion (Set.to_countable _) fun q _ => ?_
    refine MeasurableSet.biUnion (Set.to_countable _) fun a _ => ?_
    exact measurableSet_Icc
  have hg_int : MeasureTheory.IntegrableOn (fun t => (f t).re) (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume := by
    have hg_cont : Continuous (fun t => (f t).re) := Complex.continuous_re.comp hf_cont
    exact (hg_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1 ∩ M) (Set.Ioc (0 : ℝ) 1 ∩ Mᶜ) :=
    Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => h2 h1
  have hunion : (Set.Ioc (0 : ℝ) 1 ∩ M) ∪ (Set.Ioc (0 : ℝ) 1 ∩ Mᶜ) = Set.Ioc (0 : ℝ) 1 := by
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  rw [← MeasureTheory.setIntegral_union hdisj (measurableSet_Ioc.inter hM_meas.compl)
    (hg_int.mono_set Set.inter_subset_left) (hg_int.mono_set Set.inter_subset_left), hunion]
