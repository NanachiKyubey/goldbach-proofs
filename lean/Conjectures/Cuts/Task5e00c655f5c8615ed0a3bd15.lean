import Mathlib

open MeasureTheory

theorem Conjectures.Cuts.Task5e00c655f5c8615ed0a3bd15 :
    (∀ (x1 : ℝ) (x2 : ℕ) (x3 : ℤ),   have x4 : ℝ → ℂ := fun (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x5, (↑(Real.log (↑x5 : ℝ) * (((16 : ℝ) * ((↑x5 : ℝ) / (↑x2 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x5 : ℝ) / (↑x2 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x5 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x4 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ));   have x5 : Set ℝ := {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x6 ∧ (↑x6 : ℝ) ≤ (↑x2 : ℝ) ^ x1 ∧ x7.natAbs.Coprime x6 ∧ x5 ∈ Set.Icc ((↑x7 : ℝ) / (↑x6 : ℝ) - (↑x2 : ℝ) ^ x1 / ((↑x6 : ℝ) * (↑x2 : ℝ))) ((↑x7 : ℝ) / (↑x6 : ℝ) + (↑x2 : ℝ) ^ x1 / ((↑x6 : ℝ) * (↑x2 : ℝ)))};   (fourierCoeffOn zero_lt_one (x5.indicator fun (x6 : ℝ) => x4 x6 ^ (2 : ℕ)) x3).re = (2 : ℝ) * (∫ (x6 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), x5.indicator (fun (x7 : ℝ) => (fourier (-x3) : AddCircle (1 : ℝ) → ℂ) (↑x7 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) * x4 x7 ^ (2 : ℕ)) x6).re) := by
  change (∀ (α : ℝ) (n : ℕ) (m : ℤ), let S : ℝ → ℂ := fun t => ∑ p ∈ Finset.range (n + (1 : ℕ)) with Nat.Prime p, (↑(Real.log (↑p : ℝ) * (((16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ))).smoothTransition)) : ℂ) * (fourier (↑p : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); let M : Set ℝ := {t : ℝ | ∃ (q : ℕ) (a : ℤ), (1 : ℕ) ≤ q ∧ (↑q : ℝ) ≤ (↑n : ℝ) ^ α ∧ a.natAbs.Coprime q ∧ t ∈ Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ))) ((↑a : ℝ) / (↑q : ℝ) + (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ)))}; (fourierCoeffOn zero_lt_one (M.indicator fun t => S t ^ (2 : ℕ)) m).re = (2 : ℝ) * (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), M.indicator (fun t => (fourier (-m) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) * S t ^ (2 : ℕ)) t).re)
  classical
  intro α n m
  dsimp only
  let w : ℕ → ℝ := fun p =>
    Real.log (↑p : ℝ) * (((16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ)) - (1 : ℝ)).smoothTransition *
      ((15 : ℝ) - (16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ))).smoothTransition)
  let S : ℝ → ℂ := fun t =>
    ∑ p ∈ Finset.range (n + 1) with Nat.Prime p,
      (↑(w p) : ℂ) * (fourier (↑p : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : AddCircle (1 : ℝ))
  let M : Set ℝ := {t : ℝ | ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (↑q : ℝ) ≤ (↑n : ℝ) ^ α ∧ a.natAbs.Coprime q ∧
    t ∈ Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ)))
      ((↑a : ℝ) / (↑q : ℝ) + (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ)))}
  let f : ℝ → ℂ := fun t => (fourier (-m) : AddCircle (1 : ℝ) → ℂ) (↑t : AddCircle (1 : ℝ)) * S t ^ (2 : ℕ)
  let g : ℝ → ℂ := M.indicator f
  have hfc : fourierCoeffOn zero_lt_one (M.indicator fun t => S t ^ (2 : ℕ)) m =
      ∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), g t := by
    rw [fourierCoeffOn_eq_integral]
    have hlen : (1 : ℝ) / ((1 : ℝ) - (0 : ℝ)) = (1 : ℝ) := by norm_num
    rw [hlen, one_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases ht : t ∈ M <;> simp [g, f, ht, smul_eq_mul]
  rw [hfc]
  change (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), g t).re = (2 : ℝ) * (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), g t).re
  have hM_meas : MeasurableSet M := by
    change MeasurableSet {t : ℝ | ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (↑q : ℝ) ≤ (↑n : ℝ) ^ α ∧ a.natAbs.Coprime q ∧
      t ∈ Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ)))
        ((↑a : ℝ) / (↑q : ℝ) + (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ)))}
    simp only [Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter measurableSet_Icc))
  have hS_cont : Continuous S := by
    dsimp only [S]
    refine continuous_finsetSum _ fun p _ => ?_
    exact Continuous.mul continuous_const ((fourier (↑p : ℤ)).continuous.comp continuous_quotient_mk')
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact Continuous.mul ((fourier (-m)).continuous.comp continuous_quotient_mk') (hS_cont.pow 2)
  have hg_int : ∀ (a b : ℝ), IntervalIntegrable g volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    exact (hf_cont.intervalIntegrable (μ := volume) a b).def'.indicator hM_meas
  have hcop_sub : ∀ {q : ℕ} {a : ℤ}, a.natAbs.Coprime q → ((q : ℤ) - a).natAbs.Coprime q := by
    intro q a hc
    rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
    apply Nat.eq_one_of_dvd_one
    rw [← hc]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right ((q : ℤ) - a).natAbs q)
    let d : ℕ := Nat.gcd ((q : ℤ) - a).natAbs q
    have hd1 : (d : ℤ) ∣ ((q : ℤ) - a) := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ((q : ℤ) - a).natAbs q)
    have hd2 : (d : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ((q : ℤ) - a).natAbs q)
    have hda : (d : ℤ) ∣ a := by
      have hsub := dvd_sub hd2 hd1
      simpa using hsub
    exact Int.natCast_dvd.mp hda
  have hM_refl : ∀ (y : ℝ), y ∈ M → 1 - y ∈ M := by
    rintro y ⟨q, a, hq1, hqα, hcop, hy1, hy2⟩
    refine ⟨q, (q : ℤ) - a, hq1, hqα, hcop_sub hcop, ?_, ?_⟩
    · have hq_ne : (↑q : ℝ) ≠ 0 := by positivity
      have hcast : (↑((q : ℤ) - a) : ℝ) / (↑q : ℝ) = (1 : ℝ) - (↑a : ℝ) / (↑q : ℝ) := by
        push_cast
        field_simp [hq_ne]
      rw [hcast]
      linarith
    · have hq_ne : (↑q : ℝ) ≠ 0 := by positivity
      have hcast : (↑((q : ℤ) - a) : ℝ) / (↑q : ℝ) = (1 : ℝ) - (↑a : ℝ) / (↑q : ℝ) := by
        push_cast
        field_simp [hq_ne]
      rw [hcast]
      linarith
  have hM_symm : ∀ (t : ℝ), (1 - t ∈ M) ↔ (t ∈ M) := by
    intro t
    constructor
    · intro h1t
      have h2 := hM_refl (1 - t) h1t
      ring_nf at h2
      exact h2
    · exact hM_refl t
  have hf_refl : ∀ (k : ℤ) (t : ℝ),
      (fourier k : AddCircle (1 : ℝ) → ℂ) (↑((1 : ℝ) - t)) =
        (starRingEnd ℂ) ((fourier k : AddCircle (1 : ℝ) → ℂ) (↑t)) := by
    intro k t
    have h1 : (↑((1 : ℝ) - t) : AddCircle (1 : ℝ)) = -(↑t : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.mk_sub]
      have hz : (↑(1 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, by simp⟩
      rw [hz, zero_sub]
    rw [h1, ← fourier_neg]
    simp [fourier_apply]
  have hS_refl : ∀ (t : ℝ), S (1 - t) = (starRingEnd ℂ) (S t) := by
    intro t
    dsimp only [S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    exact hf_refl (↑p : ℤ) t
  have hg_conj : ∀ (t : ℝ), g (1 - t) = (starRingEnd ℂ) (g t) := by
    intro t
    by_cases ht : t ∈ M
    · have ht1 : 1 - t ∈ M := (hM_symm t).mpr ht
      simp only [g, Set.indicator_of_mem ht, Set.indicator_of_mem ht1, f]
      rw [hf_refl (-m) t, hS_refl t, ← map_pow, ← map_mul]
    · have ht1 : 1 - t ∉ M := fun h => ht ((hM_symm t).mp h)
      simp [g, ht, ht1]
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
