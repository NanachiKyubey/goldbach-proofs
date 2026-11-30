import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

open MeasureTheory Set

theorem Conjectures.Cuts.Taskf4824f8a450d2d51ee5eb78b : (∀ (x1 : ℝ), (0 : ℝ) ≤ x1 → ∀ (x3 : Fin (17 : ℕ) → Set (ℝ × ℝ)), (∀ (x4 : Fin (17 : ℕ)), MeasurableSet (x3 x4)) → (∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → Disjoint (x3 x5) (x3 x6)) → (∀ (x6 : Fin (17 : ℕ)), x3 x6 ⊆ Set.Icc ((0 : ℝ), (0 : ℝ)) (x1, x1)) → (∀ (x7 : Fin (17 : ℕ)), (MeasureTheory.MeasureSpace.volume : Set (ℝ × ℝ) → ENNReal) (x3 x7) = (1 : ENNReal)) → (17 : ℝ) ≤ x1 ^ (2 : ℕ)) := by
  intro x1 hx X hmeas hdisj hsub hvol
  let B : Set (ℝ × ℝ) := Set.Icc ((0 : ℝ), (0 : ℝ)) (x1, x1)
  have hBdef : B = Set.Icc (0 : ℝ) x1 ×ˢ Set.Icc (0 : ℝ) x1 := by
    ext p
    simp only [B, Set.mem_Icc, Set.mem_prod]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hBvol : volume B = ENNReal.ofReal (x1 ^ 2) := by
    rw [hBdef, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    simp only [Real.volume_Icc, sub_zero]
    rw [← ENNReal.ofReal_mul hx]
    congr 1
    ring
  have hunionvol : volume (⋃ i, X i) = (17 : ENNReal) := by
    rw [show (⋃ i, X i) = ⋃ i ∈ (Finset.univ : Finset (Fin 17)), X i from by
      simp]
    rw [MeasureTheory.measure_biUnion_finset (f := X) (s := (Finset.univ : Finset (Fin 17)))]
    · simp [hvol]
    · intro i _ j _ hij
      exact hdisj i j hij
    · intro i _
      exact hmeas i
  have hle : (17 : ENNReal) ≤ volume B := by
    calc (17 : ENNReal) = volume (⋃ i, X i) := hunionvol.symm
      _ ≤ volume B := measure_mono (Set.iUnion_subset hsub)
  rw [hBvol] at hle
  have h' : ENNReal.ofReal (17 : ℝ) ≤ ENNReal.ofReal (x1 ^ 2) := by
    simpa using hle
  exact (ENNReal.ofReal_le_ofReal_iff (p := (17 : ℝ)) (q := x1 ^ 2) (sq_nonneg x1)).mp h'
