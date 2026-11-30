import Mathlib

open MeasureTheory

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Taskde4c5e972426f8d5d7ff53fb :
    (∀ (x1 : ℝ) (x2 : ℕ),   have x3 : ℝ → ℂ := fun (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (↑(Real.log (↑x4 : ℝ) * (((16 : ℝ) * ((↑x4 : ℝ) / (↑x2 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x4 : ℝ) / (↑x2 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x4 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x3 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ));   have x4 : Set ℝ := {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℤ), (1 : ℕ) ≤ x5 ∧ (↑x5 : ℝ) ≤ (↑x2 : ℝ) ^ x1 ∧ x6.natAbs.Coprime x5 ∧ x4 ∈ Set.Icc ((↑x6 : ℝ) / (↑x5 : ℝ) - (↑x2 : ℝ) ^ x1 / ((↑x5 : ℝ) * (↑x2 : ℝ))) ((↑x6 : ℝ) / (↑x5 : ℝ) + (↑x2 : ℝ) ^ x1 / ((↑x5 : ℝ) * (↑x2 : ℝ)))};   intervalIntegral (x4ᶜ.indicator fun (x5 : ℝ) => ‖x3 x5‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume = (2 : ℝ) * intervalIntegral (x4ᶜ.indicator fun (x5 : ℝ) => ‖x3 x5‖ ^ (4 : ℕ)) (0 : ℝ) (1 / 2 : ℝ) MeasureTheory.MeasureSpace.volume) := by
  change (∀ (α : ℝ) (n : ℕ), let S : ℝ → ℂ := fun t => ∑ p ∈ Finset.range (n + (1 : ℕ)) with Nat.Prime p, (↑(Real.log (↑p : ℝ) * (((16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ))).smoothTransition)) : ℂ) * (fourier (↑p : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); let M : Set ℝ := {t : ℝ | ∃ (q : ℕ) (a : ℤ), (1 : ℕ) ≤ q ∧ (↑q : ℝ) ≤ (↑n : ℝ) ^ α ∧ a.natAbs.Coprime q ∧ t ∈ Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ))) ((↑a : ℝ) / (↑q : ℝ) + (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ)))}; intervalIntegral (Mᶜ.indicator fun t => ‖S t‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume = (2 : ℝ) * intervalIntegral (Mᶜ.indicator fun t => ‖S t‖ ^ (4 : ℕ)) (0 : ℝ) (1 / 2 : ℝ) MeasureTheory.MeasureSpace.volume)
  classical
  intro α n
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
  let f : ℝ → ℝ := fun t => ‖S t‖ ^ (4 : ℕ)
  let g : ℝ → ℝ := Mᶜ.indicator f
  change (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), g t) = (2 : ℝ) * (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), g t)
  have hMc_meas : MeasurableSet Mᶜ := by
    apply MeasurableSet.compl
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
    exact (continuous_norm.comp hS_cont).pow 4
  have hg_int : ∀ (a b : ℝ), IntervalIntegrable g volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    exact (hf_cont.intervalIntegrable (μ := volume) a b).def'.indicator hMc_meas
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
  have hMc_symm : ∀ (t : ℝ), (1 - t ∈ Mᶜ) ↔ (t ∈ Mᶜ) := by
    intro t
    simp only [Set.mem_compl_iff]
    constructor
    · intro h ht
      exact h (hM_refl t ht)
    · intro h h1t
      apply h
      have h2 := hM_refl (1 - t) h1t
      ring_nf at h2
      exact h2
  have hf_refl : ∀ (m : ℤ) (t : ℝ),
      (fourier m : AddCircle (1 : ℝ) → ℂ) (↑((1 : ℝ) - t)) =
        (starRingEnd ℂ) ((fourier m : AddCircle (1 : ℝ) → ℂ) (↑t)) := by
    intro m t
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
  have hg_even : ∀ (t : ℝ), g (1 - t) = g t := by
    intro t
    by_cases ht : t ∈ Mᶜ
    · have ht1 : 1 - t ∈ Mᶜ := (hMc_symm t).mpr ht
      simp only [g, Set.indicator_of_mem ht, Set.indicator_of_mem ht1, f]
      rw [hS_refl t, Complex.norm_conj]
    · have ht1 : 1 - t ∉ Mᶜ := fun h => ht ((hMc_symm t).mp h)
      simp [g, ht, ht1]
  have hsplit : (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), g t) =
      (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), g t) + (∫ (t : ℝ) in (1 / 2 : ℝ)..(1 : ℝ), g t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (1 / 2)) (hg_int (1 / 2) 1)).symm
  have hsub_int : (∫ (t : ℝ) in (1 / 2 : ℝ)..(1 : ℝ), g t) =
      (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), g t) := by
    have hcomp := intervalIntegral.integral_comp_sub_left g (1 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    have ha1 : (1 : ℝ) - (1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
    have hb1 : (1 : ℝ) - (0 : ℝ) = (1 : ℝ) := by norm_num
    rw [ha1, hb1] at hcomp
    rw [← hcomp]
    simp_rw [hg_even]
  rw [hsplit, hsub_int]
  ring
