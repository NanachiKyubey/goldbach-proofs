import Goldbach.DoubleSieve5Defs
import Goldbach.LinnikAssemblyAuxCircle
import Goldbach.SieveRangeLevelsAuxFourier

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Set MeasureTheory
open scoped Classical

noncomputable section

/-- Parseval for a polynomial indexed by distinct integer frequencies. -/
theorem circle_parseval (I : Finset ℕ) (c : ℕ → ℂ) :
    (∫ α in Set.Ico (0 : ℝ) 1, ‖∑ n ∈ I, c n * e ((n : ℝ) * α)‖ ^ 2) =
      ∑ n ∈ I, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hpoly (α : ℝ) :
      (((‖∑ n ∈ I, c n * e ((n : ℝ) * α)‖ ^ 2) : ℝ) : ℂ) =
        ∑ n ∈ I, ∑ t ∈ I, (c n * (starRingEnd ℂ) (c t)) *
          e ((((n : ℤ) - (t : ℤ) : ℤ) : ℝ) * α) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul, Fourier.conj_e, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      sub_mul, sub_eq_add_neg, Fourier.e_add]
    ring
  simp_rw [hpoly]
  change (∫ α, ∑ n ∈ I, ∑ t ∈ I, (c n * (starRingEnd ℂ) (c t)) *
    e ((((n : ℤ) - (t : ℤ) : ℤ) : ℝ) * α) ∂Linnik.haar) =
      (↑(∑ n ∈ I, ‖c n‖ ^ 2) : ℂ)
  rw [LinnikAssembly.integral_sum_sum_e, Complex.ofReal_sum]
  refine sum_congr rfl fun n hn => ?_
  simp only [sub_eq_zero, Nat.cast_inj]
  rw [Finset.sum_ite_eq, if_pos hn, Complex.ofReal_pow, Complex.mul_conj']

theorem ahat_parseval (A : Finset ℕ) :
    (∫ α in Set.Ico (0 : ℝ) 1, ‖srAhat A α‖ ^ 2) = m A := by
  simpa [srAhat, m, nsmul_eq_mul] using circle_parseval A (fun _ => 1)

theorem ahat_add_int (A : Finset ℕ) (α : ℝ) (i : ℤ) :
    srAhat A (α + i) = srAhat A α := by
  unfold srAhat
  refine sum_congr rfl fun n _ => ?_
  rw [← Exc.e_add_int ((n : ℝ) * α) ((n : ℤ) * i)]
  congr 1
  push_cast
  ring

theorem boxSumWith_add_int (X : ℕ) (b : DS5Plan.TwoSmoothBox)
    (mask : ℕ → ℕ → ℕ → Prop) (α : ℝ) (i : ℤ) :
    DS5Plan.boxSumWith X b mask (α + i) = DS5Plan.boxSumWith X b mask α := by
  unfold DS5Plan.boxSumWith
  refine sum_congr rfl fun n _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [← Exc.e_add_int ((n * v * w : ℕ) * α) ((n * v * w : ℕ) * i)]
    congr 2
    push_cast
    ring
  · rfl

/-- The fourth moment can be applied after selecting any measurable part of the spectrum. -/
theorem integral_sq_le_measure_fourth {S : Set ℝ} {T : ℝ → ℂ}
    (hT : IntegrableOn (fun α => ‖T α‖ ^ (4 : ℕ)) S) (hTm : AEStronglyMeasurable T (volume.restrict S))
    [IsFiniteMeasure (volume.restrict S)] :
    (∫ α in S, ‖T α‖ ^ (2 : ℕ)) ≤
      Real.sqrt (volume S).toReal * Real.sqrt (∫ α in S, ‖T α‖ ^ (4 : ℕ)) := by
  let μ := volume.restrict S
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const 1
  have h2 : MemLp (fun α => ‖T α‖ ^ (2 : ℕ)) 2 μ := by
    refine (memLp_two_iff_integrable_sq ((hTm.norm).pow 2)).2 ?_
    simpa only [IntegrableOn, Pi.pow_apply, ← pow_mul, show (2 * 2 : ℕ) = 4 from rfl] using hT
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun α => ‖T α‖ ^ (2 : ℕ))
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun α => sq_nonneg ‖T α‖)
    (by exact_mod_cast h1) (by exact_mod_cast h2)
  simpa only [μ, one_mul, one_pow, integral_const, Measure.real, smul_eq_mul, mul_one, Pi.pow_apply,
    Measure.restrict_apply_univ, Real.rpow_two, ← pow_mul, show (2 * 2 : ℕ) = 4 from rfl, Real.sqrt_eq_rpow] using hCS

end

end Goldbach.DoubleSieve5TypeI2Shell

namespace Goldbach

open Finset Set MeasureTheory
open scoped Classical

theorem ds5_spectrum_measure : DS5Plan.spectrumMeasure := by
  intro X A level hX hA hl
  let J : Set ℝ := Set.Ico 0 1
  let t := level * srEta X * m A
  let S : Set ℝ := {α ∈ J | t ≤ ‖srAhat A α‖}
  have hm : 0 < m A := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hη := SieveRangeLevels.eta_pos (Nat.one_le_cast.mpr (show 1 ≤ X by omega))
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : S ⊆ J := fun _ h => h.1
  have hSf : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr <|
    ne_of_lt ((measure_mono (μ := volume) hs).trans_lt (by simp [J, Real.volume_Ico]))
  have hc : Continuous (srAhat A) :=
    continuous_finsetSum _ fun n _ => LinnikAssembly.continuous_e_mul n
  have hSm : MeasurableSet S :=
    measurableSet_Ico.inter (measurableSet_le measurable_const hc.norm.measurable)
  have hf : IntegrableOn (fun α => ‖srAhat A α‖ ^ (2 : ℕ)) J :=
    ((hc.norm.pow 2).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hineq : (volume S).toReal * t ^ 2 ≤ m A := calc
    _ = ∫ _α in S, t ^ 2 := by rw [setIntegral_const, Measure.real, smul_eq_mul]
    _ ≤ ∫ α in S, ‖srAhat A α‖ ^ (2 : ℕ) :=
      setIntegral_mono_on (integrable_const _) (hf.mono_set hs) hSm fun _ h =>
        pow_le_pow_left₀ ht.le h.2 2
    _ ≤ ∫ α in J, ‖srAhat A α‖ ^ (2 : ℕ) :=
      setIntegral_mono_set hf (ae_of_all _ fun _ => sq_nonneg _) hs.eventuallyLE
    _ = _ := DoubleSieve5TypeI2Shell.ahat_parseval A
  have hbound := (le_div_iff₀ (pow_pos ht 2)).2 hineq
  calc
    _ ≤ m A / t ^ 2 := hbound
    _ = _ := by dsimp [t]; field_simp

end Goldbach
