import Goldbach.DoubleSieve5ProfilesAuxRamp
import Goldbach.DoubleSieve5ProfilesAuxCoarea

/-! Geometry and total mass of the two DS5 profile supports. -/

namespace Goldbach.DS5Plan

open Finset

noncomputable section

/-- The right ramp has two shoulders beyond the right table's support. -/
def rightRampSupport (X : ℕ) : Finset ℕ := (Icc 1 (Y X)).filter fun n : ℕ =>
  (n : ℝ) ∈ Set.Ioc (x X / 2 - 2 * epsShoulder X) (x X + 2 * epsShoulder X)

private theorem ramp_nonzero_bounds {lo hi w u : ℝ} (hw : 0 < w) (hu : ramp lo hi w u ≠ 0) :
    lo - w < u ∧ u < hi + w :=
  ⟨lt_of_not_ge fun h => hu (ramp_eq_zero_of_le hw h),
    lt_of_not_ge fun h => hu (ramp_eq_zero_of_ge hw h)⟩

theorem rampLeft_support {X n : ℕ} (hX : 0 < X) (h : rampLeft X n ≠ 0) :
    X / 8 < n ∧ n ≤ Y X := by
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  obtain ⟨hlo, hhi⟩ := ramp_nonzero_bounds (epsShoulder_pos hX) h
  unfold epsShoulder at hlo hhi
  have h₁ : x X < (n : ℝ) * 8 := by linarith
  have h₂ : (n : ℝ) ≤ 2 * x X := by linarith
  have hlo' : X < n * 8 := by unfold x at h₁; exact_mod_cast h₁
  have hhi' : n ≤ 2 * X := by unfold x at h₂; exact_mod_cast h₂
  exact ⟨by omega, hhi'⟩

theorem rampRight_support {X n : ℕ} (hX : 0 < X) (h : rampRight X n ≠ 0) :
    X / 8 < n ∧ n ≤ Y X := by
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  obtain ⟨hlo, hhi⟩ := ramp_nonzero_bounds (epsShoulder_pos hX) h
  unfold epsShoulder at hlo hhi
  have h₁ : x X < (n : ℝ) * 8 := by linarith
  have h₂ : (n : ℝ) ≤ 2 * x X := by linarith
  have hlo' : X < n * 8 := by unfold x at h₁; exact_mod_cast h₁
  have hhi' : n ≤ 2 * X := by unfold x at h₂; exact_mod_cast h₂
  exact ⟨by omega, hhi'⟩

theorem rampRight_eq_zero_of_notMem {X n : ℕ} (hX : 0 < X) (h : n ∉ rightRampSupport X) :
    rampRight X n = 0 := by
  by_contra hne
  obtain ⟨hn, hY⟩ := rampRight_support hX hne
  obtain ⟨hlo, hhi⟩ := ramp_nonzero_bounds (epsShoulder_pos hX) hne
  apply h
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hY⟩, ?_, ?_⟩
  · linarith
  · linarith

theorem rampLeft_variation {X : ℕ} (hX : 4 ≤ X) :
    ∑ n ∈ Icc 1 (Y X), |rampLeft X (n + 1) - rampLeft X n| ≤ 2 := by
  rw [← Ico_add_one_right_eq_Icc]
  have hlo : X ≤ (X / 2) * 4 := by omega
  have hhi : (X / 2) * 2 ≤ X := by omega
  have hlo' : (X : ℝ) ≤ ((X / 2 : ℕ) : ℝ) * 4 := by exact_mod_cast hlo
  have hhi' : ((X / 2 : ℕ) : ℝ) * 2 ≤ (X : ℝ) := by exact_mod_cast hhi
  exact ramp_variation_le_two (epsShoulder_pos (by omega)) (m := X / 2) (by omega)
    (by unfold Y; omega) (by unfold x; linarith) (by unfold x; linarith)

theorem rampRight_variation {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Icc 1 (Y X), |rampRight X (n + 1) - rampRight X n| ≤ 2 := by
  rw [← Ico_add_one_right_eq_Icc]
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  have hw := epsShoulder_pos hX
  exact ramp_variation_le_two hw (m := X) hX (by unfold Y; omega)
    (by change x X / 2 - epsShoulder X ≤ x X; linarith)
    (by change x X ≤ x X + epsShoulder X; linarith)

theorem rightRampSupport_card_le (X : ℕ) :
    (rightRampSupport X).card ≤ (1 / 2 + 1 / 131072 : ℝ) * x X + 1 := by
  let a := x X / 2 - 2 * epsShoulder X
  let b := x X + 2 * epsShoulder X
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have ha : 0 ≤ a := by unfold a epsShoulder; linarith
  have hab : a ≤ b := by unfold a b epsShoulder; linarith
  have hsub : rightRampSupport X ⊆ Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    intro n hn
    obtain ⟨hn, hna, hnb⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun h => not_le_of_gt hna ((Nat.le_floor_iff' hn0).mp h),
      (Nat.le_floor_iff' hn0).mpr hnb⟩
  have hcast : ((rightRampSupport X).card : ℝ) ≤ ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) := by
    have h := card_le_card hsub
    rw [Nat.card_Ioc] at h
    exact_mod_cast h
  rw [Nat.cast_sub (Nat.floor_mono hab)] at hcast
  have hlen : b - a = (1 / 2 + 1 / 131072 : ℝ) * x X := by unfold a b epsShoulder; ring
  linarith [Nat.floor_le (ha.trans hab), Nat.lt_floor_add_one a]

private theorem profile_mass_of_uniform {ρ w : DSWeight} (I : ℕ → Finset ℕ) {d A : ℝ}
    (hd : 0 ≤ d) (hρ : UniformProfile ρ w d) (hcard : ∀ X, (I X).card ≤ A * x X + 1)
    (hw : ∀ X n, w X n ≤ 1) (hsupp : ∀ X n, 0 < X → n ∉ I X → w X n = 0) :
    ∀ η : ℝ, 0 < η → sr2Eventually fun X => (∑ n ∈ Icc 1 (Y X), ρ X n) ≤ (d * A + η) * x X := by
  intro η hη
  obtain ⟨X₁, hX₁, hρ₁⟩ := hρ (η / 4) (by positivity)
  refine ⟨max X₁ ⌈2 * d / η⌉₊, hX₁.trans (le_max_left ..), ?_⟩
  intro X hX
  have hX₃ : 3 ≤ X := hX₁.trans ((le_max_left ..).trans hX)
  have hdX : d ≤ η / 2 * x X := by
    have h : 2 * d / η ≤ x X :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hX))
    have := (div_le_iff₀ hη).mp h
    linarith
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  have hsum : ∑ n ∈ Icc 1 (Y X), w X n ≤ A * x X + 1 := by
    calc _ = ∑ n ∈ (Icc 1 (Y X)).filter (fun n => n ∈ I X), w X n := by
           refine (sum_subset (filter_subset _ _) (fun n _ hn => ?_)).symm
           exact hsupp X n (by omega) fun hi => hn (mem_filter.mpr ⟨by assumption, hi⟩)
      _ ≤ ∑ _n ∈ (Icc 1 (Y X)).filter (fun n => n ∈ I X), (1 : ℝ) :=
           sum_le_sum fun n _ => hw X n
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact (Nat.cast_le.mpr (card_le_card fun n hn => (mem_filter.mp hn).2)).trans (hcard X)
  calc
    _ ≤ ∑ n ∈ Icc 1 (Y X), (d * w X n + η / 4) := by
      refine sum_le_sum fun n hn => ?_
      have h := (abs_le.mp (hρ₁ X ((le_max_left ..).trans hX) n hn)).2
      linarith
    _ = d * (∑ n ∈ Icc 1 (Y X), w X n) + (Y X : ℝ) * (η / 4) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc]
      simp
    _ ≤ d * (A * x X + 1) + (2 * x X) * (η / 4) := by
      rw [hY]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum hd) le_rfl
    _ ≤ _ := by linarith [hdX]

/-- A uniformly convergent left profile is charged over the full shoulder-enlarged length. -/
theorem left_profile_mass {ρ : DSWeight} {d : ℝ} (hd : 0 ≤ d) (hρ : UniformProfile ρ rampLeft d) :
    ∀ η : ℝ, 0 < η → sr2Eventually fun X =>
      (∑ n ∈ Icc 1 (Y X), ρ X n) ≤ (gamma * d / 4 + η) * x X := by
  have h := profile_mass_of_uniform (A := gamma / 4) leftExtended hd hρ
    (fun X => by simpa only [div_mul_eq_mul_div, mul_div_assoc] using leftExtended_card_le X)
    (fun X n => ramp_le_one _ _ _ _) (fun _ _ hX hn => rampLeft_eq_zero_of_notMem hX hn)
  rw [show gamma * d / 4 = d * (gamma / 4) by ring]
  exact h

theorem right_profile_mass {ρ : DSWeight} {d : ℝ} (hd : 0 ≤ d) (hρ : UniformProfile ρ rampRight d) :
    ∀ η : ℝ, 0 < η → sr2Eventually fun X =>
      (∑ n ∈ Icc 1 (Y X), ρ X n) ≤ ((1 / 2 + 1 / 131072) * d + η) * x X := by
  have h := profile_mass_of_uniform rightRampSupport hd hρ rightRampSupport_card_le
    (fun X n => ramp_le_one _ _ _ _) (fun _ _ hX hn => rampRight_eq_zero_of_notMem hX hn)
  simpa only [mul_comm d] using h

end

end Goldbach.DS5Plan
