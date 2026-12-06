import Goldbach.DoubleSieve6Closing
import Goldbach.EnergyDoubleSieve4Closing

/-! The finite mixed test and quarter cover for higher additive energy. -/

namespace Goldbach.DS6

open Finset
open scoped Classical

/-- A lower-quarter target with effective size at least `X ^ a`. -/
def EnergyTarget (X : ℕ) (a : ℝ) (k : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.Nonempty ∧ x X ^ a * (energy k A : ℝ) ≤ m A ^ (2 * k)

theorem EnergyTarget.support {X k : ℕ} {a : ℝ} {A : Finset ℕ} (h : EnergyTarget X a k A) :
    A ⊆ Icc X (Y X) :=
  h.1.trans ((filter_subset _ _).trans (filter_subset _ _))

theorem EnergyTarget.effective_size {X k : ℕ} {a : ℝ} {A : Finset ℕ}
    (h : EnergyTarget X a k A) : x X ^ a ≤ EnergySeventh.effSize k A :=
  (le_div_iff₀ (EnergySeventh.energy_cast_pos h.2.1)).2 h.2.2

/-- The mixed branch estimate at a specified energy order. -/
def EnergyBranchBound (b : Branch) (p : SRParams) (a : ℝ) (k : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X a k A →
    b.mixed p X A < η * x X * m A

private theorem no_energy_target_of {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams)
    {a c : ℝ} {k : ℕ} (hc : 0 < c) (hGap : centeredGap B p c)
    (hBranch : ∀ i, EnergyBranchBound (B i) p a k) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ¬ EnergyTarget X a k A := by
  let total := ∑ i, |(B i).coefficient|
  have hDen : 0 < total + 1 := add_pos_of_nonneg_of_pos
    (sum_nonneg fun i _ => abs_nonneg (B i).coefficient) zero_lt_one
  let η := c / (total + 1)
  have hη : 0 < η := div_pos hc hDen
  have hBudget : η * total < c := calc
    _ < η * (total + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
    _ = c := div_mul_cancel₀ _ hDen.ne'
  obtain ⟨X₀, hX₀, hMixed⟩ := ds6_mixed_test B p c hGap
  have hAll := fun i => hBranch i η hη
  choose threshold _hThreshold hAt using hAll
  refine ⟨max X₀ (univ.sup threshold), hX₀.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  have hx := SieveRangeClosing.x_pos (hX₀.trans ((le_max_left _ _).trans hX))
  have hm := EnergySeventh.m_pos hA.2.1
  have hLimit (i : ι) : threshold i ≤ X :=
    ((le_sup (mem_univ i)).trans (le_max_right _ _)).trans hX
  have hLower := hMixed X ((le_max_left _ _).trans hX) A hA.1
  have hUpper : ∑ i, |(B i).coefficient| * (B i).mixed p X A ≤ (η * total) * x X * m A := calc
    _ ≤ ∑ i, |(B i).coefficient| * (η * x X * m A) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hAt i X (hLimit i) A hA).le (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; change total * (η * x X * m A) = _; ring
  exact (not_lt_of_ge (hLower.trans hUpper))
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hBudget hx) hm)

/-- Uniform energy branch bounds at `a` give the hereditary energy conclusion
at every exponent `β > a`. -/
theorem energy_of_branchBounds {ι : Type} [Fintype ι] (B : ι → Branch) (p : SRParams)
    {a β c : ℝ} {k : ℕ} (ha : 0 ≤ a) (hβ : a < β) (hk : 1 ≤ k) (hc : 0 < c)
    (hGap : centeredGap B p c) (hBranch : ∀ i, EnergyBranchBound (B i) p a k) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-β) := by
  obtain ⟨X₁, _, hnone⟩ := no_energy_target_of B p hc hGap hBranch
  have hCover := EnergyDS4.ed4_cover hk ha
    (fun Z hZ A hA hne => lt_of_not_ge fun h => hnone Z hZ A ⟨hA, hne, h⟩)
  let C := (5 : ℝ) ^ (2 * k) * (2 : ℝ) ^ a
  obtain ⟨X₂, hX₂, hAbsorb⟩ := ps_log_budget_of C (β - a) 0 (sub_pos.mpr hβ)
  refine ⟨max (max X₁ 4) X₂, fun X hX A hA => ?_⟩
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hC : C ≤ (X : ℝ) ^ (β - a) := (le_abs_self C).trans
    (by simpa only [x, pow_zero, mul_one] using hAbsorb X (by omega))
  have h := hCover X (by omega) A hA
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le] at h
  have h' : (A.card : ℝ) ^ (2 * k) ≤ (C * (X : ℝ) ^ a) * (energy k A : ℝ) := by
    simpa only [C, mul_assoc] using h
  have hScale : C * (X : ℝ) ^ a ≤ (X : ℝ) ^ β := calc
    _ ≤ (X : ℝ) ^ (β - a) * (X : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  have hPow := mul_le_mul_of_nonneg_right hScale (Nat.cast_nonneg (energy k A))
  rw [ge_iff_le, Real.rpow_neg hx.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hx β),
    mul_comm (energy k A : ℝ)]
  exact h'.trans hPow

/-- The upper-energy hypothesis is the usual DS4 small-energy corollary. -/
theorem small_energy_of_energy {β : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hEnergy : ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-β)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ β := by
  obtain ⟨X₀, hAt⟩ := hEnergy
  refine ⟨max X₀ 1, fun X hX A hA κ hκ hSmall => ?_⟩
  have h := hAt X (by omega) A hA
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hPos := Real.rpow_pos_of_pos hx β
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, ge_iff_le, div_le_iff₀ hPos] at h
  rcases Nat.eq_zero_or_pos A.card with hZero | hCard
  · rw [hZero, Nat.cast_zero, zero_pow (by omega)]
    exact mul_nonneg hκ hPos.le
  · have hMass : 0 < (A.card : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hCard) _
    apply le_of_mul_le_mul_left _ hMass
    calc
      (A.card : ℝ) ^ k * (A.card : ℝ) ^ k = (A.card : ℝ) ^ (2 * k) := by
        rw [← pow_add, two_mul]
      _ ≤ (energy k A : ℝ) * (X : ℝ) ^ β := h
      _ ≤ (κ * (A.card : ℝ) ^ k) * (X : ℝ) ^ β :=
        mul_le_mul_of_nonneg_right hSmall hPos.le
      _ = _ := by ring

end Goldbach.DS6
