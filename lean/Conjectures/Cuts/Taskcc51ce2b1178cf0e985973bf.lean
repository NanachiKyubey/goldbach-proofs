import Mathlib
import Conjectures.TwinPrimes.SiftedCorrelation
import Conjectures.TwinPrimes.CosinePlancherel
import Conjectures.TwinPrimes.ThetaErrorBudget
import Conjectures.TwinPrimes.WindowEndpointOverhang
import Conjectures.TwinPrimes.RoughWindowPrimeExtraction
import Conjectures.TwinPrimes.ShiftedCharacterJacobi
import Conjectures.TwinPrimes.PrimeWheelProgressionBudget
import Conjectures.TwinPrimes.WheelMarginalCounterexample

theorem Conjectures.Cuts.Taskcc51ce2b1178cf0e985973bf : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) | x1 < x2 ∧ (50 : ℕ) * x2 < (51 : ℕ) * x1}; ∀ (x2 : ℕ) (x3 : ℕ → ℝ), (∀ x4 ∉ x1 x2, x3 x4 = (0 : ℝ)) → ∑ x5 : ZMod ((2 : ℕ) * x2 + (5 : ℕ)), ((ZMod.stdAddChar : ZMod ((2 : ℕ) * x2 + (5 : ℕ)) → ℂ) ((2 : ZMod ((2 : ℕ) * x2 + (5 : ℕ))) * x5)).re * ‖(ZMod.dft : (ZMod ((2 : ℕ) * x2 + (5 : ℕ)) → ℂ) → ZMod ((2 : ℕ) * x2 + (5 : ℕ)) → ℂ) (fun (x6 : ZMod ((2 : ℕ) * x2 + (5 : ℕ))) => (↑(x3 x6.val) : ℂ)) x5‖ ^ (2 : ℕ) = (↑((2 : ℕ) * x2 + (5 : ℕ)) : ℝ) * ∑ x5 ∈ x1 x2 with x5 + (2 : ℕ) ∈ x1 x2, x3 x5 * x3 (x5 + (2 : ℕ))) := by
  intro W n x3 hsupp
  rw [show W = fun x1 : ℕ => {x2 ∈ Finset.range (2 * x1 + 1) | x1 < x2 ∧ 50 * x2 < 51 * x1}
    from rfl] at hsupp ⊢
  beta_reduce at hsupp ⊢
  haveI : NeZero (2 * n + 5) := ⟨by omega⟩
  rw [Conjectures.TwinPrimes.CosinePlancherel (2 * n + 5) (fun j => x3 (ZMod.val j))]
  beta_reduce
  congr 1
  have step1 : (∑ j : ZMod (2 * n + 5), x3 (ZMod.val j) * x3 (ZMod.val (j + 2)))
      = ∑ v ∈ Finset.range (2 * n + 5), x3 v * x3 ((v + 2) % (2 * n + 5)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun v => x3 v * x3 ((v + 2) % (2 * n + 5))) (2 * n + 5)]
    apply Fintype.sum_equiv ((ZMod.finEquiv (2 * n + 5)).toEquiv.symm)
    intro j
    have hval : ((((ZMod.finEquiv (2 * n + 5)).toEquiv.symm j : Fin (2 * n + 5))).val)
        = ZMod.val j := rfl
    rw [hval, ZMod.val_add]
    have h2 : (2 : ZMod (2 * n + 5)).val = 2 := by
      rw [show (2 : ZMod (2 * n + 5)) = ((2 : ℕ) : ZMod (2 * n + 5)) from Nat.cast_ofNat.symm]
      exact ZMod.val_cast_of_lt (by omega)
    rw [h2]
  rw [step1]
  have step2 : (∑ v ∈ Finset.range (2 * n + 5), x3 v * x3 ((v + 2) % (2 * n + 5)))
      = ∑ v ∈ Finset.range (2 * n + 3), x3 v * x3 (v + 2) := by
    rw [show 2 * n + 5 = (2 * n + 4) + 1 by omega, Finset.sum_range_succ,
      show 2 * n + 4 = (2 * n + 3) + 1 by omega, Finset.sum_range_succ]
    have hz1 : x3 (2 * n + 3) * x3 ((2 * n + 3 + 2) % (2 * n + 5)) = 0 := by
      rw [hsupp (2 * n + 3) ?_, zero_mul]
      intro hmem
      rw [Finset.mem_filter, Finset.mem_range] at hmem
      omega
    have hz2 : x3 (2 * n + 4) * x3 ((2 * n + 4 + 2) % (2 * n + 5)) = 0 := by
      rw [hsupp (2 * n + 4) ?_, zero_mul]
      intro hmem
      rw [Finset.mem_filter, Finset.mem_range] at hmem
      omega
    rw [hz1, hz2, add_zero, add_zero]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_range] at hv
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [step2]
  symm
  apply Finset.sum_subset
  · intro v hv
    rw [Finset.mem_filter] at hv
    have hv1 := hv.1
    rw [Finset.mem_filter, Finset.mem_range] at hv1
    exact Finset.mem_range.mpr (by omega)
  · intro v hv hnv
    rw [Finset.mem_range] at hv
    rw [Finset.mem_filter] at hnv
    by_cases h1 : v ∈ {x2 ∈ Finset.range (2 * n + 1) | n < x2 ∧ 50 * x2 < 51 * n}
    · have h2 : v + 2 ∉ {x2 ∈ Finset.range (2 * n + 1) | n < x2 ∧ 50 * x2 < 51 * n} := by
        intro hmem
        exact hnv ⟨h1, hmem⟩
      rw [hsupp (v + 2) h2, mul_zero]
    · rw [hsupp v h1, zero_mul]
