import Mathlib

/-!
Adapted from the fleet proof of L-goldbach-cut-58f4953ad4976e58146e42f4
(`Conjectures.Cuts.Task58f4953ad4976e58146e42f4`), which is on the same route and
uses the same reflection `t ↦ 1 - t`.

The integrand is `1_{M^c}(t) · X_u(t) X_v(t) e(-n t)`, where `M` is the Farey
major-arc set.  The reflection `t ↦ 1 - t` maps `M` to itself (`a/q ↦ (q-a)/q`,
coprimality by `Nat.coprime_self_sub_left`), and it conjugates the integrand:
the coefficient family is real, so both exponential sums are conjugated
(`sum_reflect`), and so is the phase `e(-n t)` (`phase_reflect` with `k = -n`).
Hence `∫_{1/2}^{1} F = conj (∫_0^{1/2} F)`, and splitting `∫_0^1` at `1/2`
gives `∫_0^1 F = K + conj K`, whose real part is `2 · re K`.  The split needs
interval integrability, supplied by the (finite) exponential sums: the indicator
of a measurable set times a continuous function is measurable and bounded.
-/

open Finset MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Conjectures.Cuts.Task52931894e680b8bf3e89956e_aux

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

noncomputable def exponentialSum (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n+1), (u k:ℂ)*phase ((k:ℝ)*t)

noncomputable def kernel (n : ℕ) (u v : ℕ → ℝ) (x : ℝ) : ℂ :=
  exponentialSum n u x * exponentialSum n v x * phase (-(n:ℝ)*x)

private theorem phase_reflect (k : ℤ) (t : ℝ) :
    phase ((k:ℝ)*(1-t)) = conj (phase ((k:ℝ)*t)) := by
  unfold phase
  rw [← Complex.exp_conj]
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  rw [show (2*(Real.pi:ℂ)*((k:ℂ)*(1-(t:ℂ))))*Complex.I =
    (k:ℂ)*(2*Real.pi*Complex.I) + 2*Real.pi*((k:ℂ)*t)*(-Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private theorem sum_reflect (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    exponentialSum n u (1-t) = conj (exponentialSum n u t) := by
  unfold exponentialSum
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  simpa using congrArg (fun z : ℂ => (u k:ℂ)*z) (phase_reflect (k:ℤ) t)

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

/-- Reflection of the minor-arc integrand. -/
theorem reflect (A : Set ℝ) (hA : ∀ t : ℝ, t ∈ A → 1 - t ∈ A)
    (n : ℕ) (u v : ℕ → ℝ) (t : ℝ) :
    Aᶜ.indicator (kernel n u v) (1 - t) = conj (Aᶜ.indicator (kernel n u v) t) := by
  have hm : 1 - t ∈ A ↔ t ∈ A :=
    ⟨fun h => by have h' := hA (1 - t) h; simpa using h', hA t⟩
  by_cases ht : t ∈ A
  · simp [ht, hm]
  · have hn := phase_reflect (-(n:ℤ)) t
    push_cast at hn
    simpa [kernel, ht, hm, sum_reflect] using congrArg
      (fun z : ℂ => conj (exponentialSum n u t) * conj (exponentialSum n v t) * z) hn

/-- The minor-arc integrand is measurable and bounded, hence interval integrable. -/
theorem intervalIntegrable_indicator (A : Set ℝ) (hAm : MeasurableSet A)
    (n : ℕ) (u v : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (Aᶜ.indicator (kernel n u v)) volume a b := by
  have hker : Continuous (kernel n u v) := by
    unfold kernel exponentialSum phase
    fun_prop
  have hF : Measurable (Aᶜ.indicator (kernel n u v)) := hker.measurable.indicator hAm.compl
  have hbd : ∀ t : ℝ, ‖Aᶜ.indicator (kernel n u v) t‖ ≤
      (∑ k ∈ range (n+1), |u k|) * (∑ k ∈ range (n+1), |v k|) := by
    intro t
    have h1 : ∀ w : ℕ → ℝ, ‖exponentialSum n w t‖ ≤ ∑ k ∈ range (n+1), |w k| := by
      intro w
      unfold exponentialSum
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_phase, mul_one]
    by_cases ht : t ∈ Aᶜ
    · rw [Set.indicator_of_mem ht]
      unfold kernel
      rw [norm_mul, norm_mul, norm_phase, mul_one]
      exact mul_le_mul (h1 u) (h1 v) (norm_nonneg _)
        (Finset.sum_nonneg fun k _ => abs_nonneg _)
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)
        (Finset.sum_nonneg fun k _ => abs_nonneg _)
  have hfin : volume (Set.uIoc a b) < ∞ := by
    rw [Set.uIoc]
    exact measure_Ioc_lt_top
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound hfin (hF.aestronglyMeasurable.restrict)
    ((∑ k ∈ range (n+1), |u k|) * (∑ k ∈ range (n+1), |v k|)) ?_
  exact Filter.Eventually.of_forall hbd

end Conjectures.Cuts.Task52931894e680b8bf3e89956e_aux

open Conjectures.Cuts.Task52931894e680b8bf3e89956e_aux

theorem Conjectures.Cuts.Task52931894e680b8bf3e89956e :
    ∀ (x1 : ℕ) (x2 x3 : ℕ → ℝ),   have x4 : ℕ := ⌊(↑x1 : ℝ) ^ (1 / 3 : ℝ)⌋₊;   have x5 : ℝ → ℂ := fun (x5 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x5) : ℂ) * Complex.I);   have x6 : (ℕ → ℝ) → ℝ → ℂ := fun (x6 : ℕ → ℝ) (x7 : ℝ) => ∑ x8 ∈ Finset.range (x1 + (1 : ℕ)), (↑(x6 x8) : ℂ) * x5 ((↑x8 : ℝ) * x7);   have x7 : Set ℝ := {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x4 * Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x1 : ℝ))};   (∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), x7ᶜ.indicator (fun (x9 : ℝ) => x6 x2 x9 * x6 x3 x9 * x5 (-(↑x1 : ℝ) * x9)) x8).re = (2 : ℝ) * (∫ (x8 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), x7ᶜ.indicator (fun (x9 : ℝ) => x6 x2 x9 * x6 x3 x9 * x5 (-(↑x1 : ℝ) * x9)) x8).re := by
  intro x1 x2 x3 x4 x5 x6 x7
  change (∫ t in (0:ℝ)..1, x7ᶜ.indicator (kernel x1 x2 x3) t).re =
    2 * (∫ t in (0:ℝ)..(1/2:ℝ), x7ᶜ.indicator (kernel x1 x2 x3) t).re
  set F := x7ᶜ.indicator (kernel x1 x2 x3)
  have hsym : ∀ t : ℝ, t ∈ x7 → 1 - t ∈ x7 := by
    rintro t ⟨q, a, hq, hQ, ha, hc, hr⟩
    refine ⟨q, q - a, hq, hQ, Nat.sub_le _ _, (Nat.coprime_self_sub_left ha).2 hc, ?_⟩
    rw [Nat.cast_sub ha]
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [show 1 - t - ((q:ℝ) - a) / q = -(t - (a:ℝ)/q) by field_simp; ring, abs_neg]
    exact hr
  have hmeas : MeasurableSet x7 := by
    have hS : x7 = ⋃ q : ℕ, ⋃ a : ℕ, {t : ℝ |
        (1 ≤ q ∧ q ≤ x4 ∧ a ≤ q ∧ a.Coprime q) ∧
        |t - (a:ℝ)/(q:ℝ)| ≤
          (↑((256 : ℕ) * x4 * Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) /
            ((q:ℝ) * (x1:ℝ))} := by
      ext t
      simp only [x7, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, a, hq1, hq2, ha, hc, hr⟩
        exact ⟨q, a, ⟨hq1, hq2, ha, hc⟩, hr⟩
      · rintro ⟨q, a, ⟨hq1, hq2, ha, hc⟩, hr⟩
        exact ⟨q, a, hq1, hq2, ha, hc, hr⟩
    rw [hS]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    by_cases h : (1 ≤ q ∧ q ≤ x4 ∧ a ≤ q ∧ a.Coprime q)
    · have hset : {t : ℝ | (1 ≤ q ∧ q ≤ x4 ∧ a ≤ q ∧ a.Coprime q) ∧
          |t - (a:ℝ)/(q:ℝ)| ≤
            (↑((256 : ℕ) * x4 * Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) /
              ((q:ℝ) * (x1:ℝ))} =
          {t : ℝ | |t - (a:ℝ)/(q:ℝ)| ≤
            (↑((256 : ℕ) * x4 * Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) /
              ((q:ℝ) * (x1:ℝ))} := by
        ext t
        exact ⟨fun h2 => h2.2, fun h2 => ⟨h, h2⟩⟩
      rw [hset]
      exact measurableSet_le ((continuous_id.sub continuous_const).abs.measurable)
        measurable_const
    · have hset : {t : ℝ | (1 ≤ q ∧ q ≤ x4 ∧ a ≤ q ∧ a.Coprime q) ∧
          |t - (a:ℝ)/(q:ℝ)| ≤
            (↑((256 : ℕ) * x4 * Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) /
              ((q:ℝ) * (x1:ℝ))} = ∅ := by
        ext t
        exact ⟨fun h2 => (h h2.1).elim, fun h2 => (Set.notMem_empty t h2).elim⟩
      rw [hset]
      exact MeasurableSet.empty
  have hint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b =>
    intervalIntegrable_indicator x7 hmeas x1 x2 x3 a b
  have hf : ∀ t : ℝ, F (1 - t) = conj (F t) := fun t => reflect x7 hsym x1 x2 x3 t
  have hsplit : (∫ t in (0:ℝ)..1, F t) =
      (∫ t in (0:ℝ)..(1/2:ℝ), F t) + (∫ t in (1/2:ℝ)..1, F t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 (1/2)) (hint (1/2) 1)).symm
  have hsec : (∫ t in (1/2:ℝ)..1, F t) = conj (∫ t in (0:ℝ)..(1/2:ℝ), F t) := by
    have h1 : (1:ℝ) - 1 = 0 := by norm_num
    have h2 : (1:ℝ) - 1/2 = 1/2 := by norm_num
    calc (∫ t in (1/2:ℝ)..1, F t) = ∫ t in (1/2:ℝ)..1, conj (F (1 - t)) := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          have h := hf (1 - t)
          simp only [sub_sub_cancel] at h
          exact h
      _ = conj (∫ t in (1/2:ℝ)..1, F (1 - t)) := by
          simp [intervalIntegral, integral_conj]
      _ = conj (∫ t in (1 - 1)..(1 - (1/2:ℝ)), F t) := by
          rw [intervalIntegral.integral_comp_sub_left]
      _ = conj (∫ t in (0:ℝ)..(1/2:ℝ), F t) := by rw [h1, h2]
  rw [hsplit, hsec]
  rw [Complex.add_re, Complex.conj_re]
  ring
