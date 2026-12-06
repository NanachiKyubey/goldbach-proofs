import Goldbach.DoubleSieve4ProfileMassTaper

/-! # Double sieve 4 · A2m: closing the profile mass using the two tapered shoulders -/

namespace Goldbach

noncomputable section

namespace Ds4Am

/-- The unit interval of each nonzero trapezoid sample satisfies the core profile hypotheses. -/
lemma AB_facts {X n : ℕ} (hx100 : 100 ≤ x X) (hw : dsRw X n ≠ 0) :
    0 < (n : ℝ) - 1 ∧ (n : ℝ) - 1 ≤ n ∧ x X ≤ 5 * ((n : ℝ) - 1) ∧
      (n : ℝ) - 1 ≤ x X ∧ (n : ℝ) ≤ 3 * ((n : ℝ) - 1) := by
  have hX : 0 < X := by
    have hx : 0 < x X := by linarith
    unfold x at hx
    exact_mod_cast hx
  obtain ⟨hleft, hright⟩ := DsM1.dsRw_support hX hw
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Multiply the unit-interval bounds by the trapezoid samples and sum. -/
lemma rho_sum_gen {X : ℕ} (hx100 : 100 ≤ x X) (F : ℝ → ℝ) (κ C : ℝ) (hC : 0 ≤ C)
    (hcore : ∀ n : ℕ, dsRw X n ≠ 0 → κ * (F n - F ((n : ℝ) - 1)) ≤ C) :
    ∑ n ∈ Finset.Icc 1 (Y X), κ * dsRw X n * (F n - F ((n : ℝ) - 1)) ≤
      (257 / 256 * (x X / 4) + 2) * C := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (Y X), dsRw X n * C := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hw : dsRw X n = 0
      · simp [hw]
      · calc
          _ = dsRw X n * (κ * (F n - F ((n : ℝ) - 1))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hcore n hw) (DsM1.dsRw_nonneg X n)
    _ = (∑ n ∈ Finset.Icc 1 (Y X), dsRw X n) * C := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (taper_sum_le hx100) hC

/-- The closing argument. -/
theorem close_gen {M E : ℝ} (hM : 0 ≤ M) (hE : 0 < E) (S : ℕ → ℝ)
    (hS : ∀ X : ℕ, 100 ≤ X → S X ≤ (257 / 256 * (x X / 4) + 2) * (M + E / Real.log (x X))) {η : ℝ}
    (hη : 0 < η) : sr2Eventually fun X => S X ≤ (257 / 256 * M + η) * (x X / 4) := by
  set K1 : ℝ := 2 * (257 / 256) * E / η with hK1
  have hK1pos : 0 < K1 := by positivity
  set N0 : ℕ := ⌈Real.exp 1⌉₊
  set N1 : ℕ := ⌈Real.exp K1⌉₊
  set N2 : ℕ := ⌈16 * (M + E) / η⌉₊
  refine ⟨max 100 (max N0 (max N1 N2)), le_trans (by norm_num) (le_max_left _ _),
    fun X hX => ?_⟩
  have hX100 : 100 ≤ X := (le_max_left _ _).trans hX
  have hXN0 : N0 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXN1 : N1 ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXN2 : N2 ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hx100 : (100 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX100
  have hx : 1 < x X := by linarith
  have hx0 : 0 < x X := by linarith
  have hl := Real.log_pos hx
  set ℓ := Real.log (x X) with hℓ
  have hlogge : ∀ (K : ℝ) (N : ℕ), N = ⌈Real.exp K⌉₊ → N ≤ X → K ≤ ℓ := by
    intro K N hN hNX
    have : Real.exp K ≤ x X := by
      have h1 : Real.exp K ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
      have h2 : (N : ℝ) ≤ x X := by unfold x; exact_mod_cast hNX
      linarith
    have := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp] at this
  have hℓ1 : 1 ≤ ℓ := hlogge 1 N0 rfl hXN0
  have hℓK : K1 ≤ ℓ := hlogge K1 N1 rfl hXN1
  have hxN2 : 16 * (M + E) / η ≤ x X := by
    have h1 : 16 * (M + E) / η ≤ (N2 : ℝ) := Nat.le_ceil _
    have h2 : (N2 : ℝ) ≤ x X := by unfold x; exact_mod_cast hXN2
    linarith
  have hcore := hS X hX100
  rw [← hℓ] at hcore
  have hEl : E / ℓ ≤ η / (2 * (257 / 256)) := by
    rw [div_le_div_iff₀ hl (by positivity)]
    have : E * (2 * (257 / 256)) = K1 * η := by rw [hK1]; field_simp
    nlinarith
  have hEl1 : E / ℓ ≤ E := div_le_self hE.le hℓ1
  have hEl0 : 0 ≤ E / ℓ := by positivity
  have h2 : 2 * (M + E / ℓ) ≤ η / 2 * (x X / 4) := by
    have : 16 * (M + E) ≤ η * x X := by
      rw [div_le_iff₀ hη] at hxN2; linarith
    have e : η / 2 * (x X / 4) = (η * x X) / 8 := by ring
    rw [e]
    calc 2 * (M + E / ℓ) ≤ 2 * (M + E) := by
          have := hEl1; nlinarith
      _ = 16 * (M + E) / 8 := by ring
      _ ≤ η * x X / 8 := div_le_div_of_nonneg_right this (by norm_num)
  calc S X ≤ (257 / 256 * (x X / 4) + 2) * (M + E / ℓ) := hcore
    _ = 257 / 256 * M * (x X / 4) + 257 / 256 * (x X / 4) * (E / ℓ) +
          2 * (M + E / ℓ) := by ring
    _ ≤ 257 / 256 * M * (x X / 4) + 257 / 256 * (x X / 4) * (η / (2 * (257 / 256))) +
          η / 2 * (x X / 4) := by gcongr
    _ = (257 / 256 * M + η) * (x X / 4) := by field_simp; ring

end Ds4Am

end

end Goldbach
