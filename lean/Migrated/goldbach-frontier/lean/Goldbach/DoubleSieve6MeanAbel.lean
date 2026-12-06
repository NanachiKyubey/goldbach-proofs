import Goldbach.DoubleSieve6Profiles
import Goldbach.DoubleSieve5Mean
import Batteries.Tactic.OpenPrivate

/-! Signed subinterval and class estimates tested against both common ramps. -/

namespace Goldbach.DS6

open Finset
open scoped Classical

noncomputable section

open private reflectedProfile_abs_le reflectedProfile_variation subinterval_mean_error
  from Goldbach.DoubleSieve5Mean

def rampedTest (s : Slot) (ρ : DSWeight) (X N j : ℕ) : ℝ :=
  commonCutoff s X j * DS5Plan.reflectedProfile ρ X N j

theorem rampedTest_abel_budget (s : Slot) {ρ : DSWeight} {X N : ℕ} {C : ℝ}
    (hX : 0 < X) (hN : N ≤ Y X) (hC : 0 ≤ C)
    (hρ : ∀ j ∈ Icc 1 (Y X), 0 ≤ ρ X j ∧ ρ X j ≤ C)
    (hVar : ∑ j ∈ Icc 1 (Y X), |ρ X (j + 1) - ρ X j| ≤ C) :
    |rampedTest s ρ X N (Y X)| +
      ∑ j ∈ Ico 0 (Y X), |rampedTest s ρ X N (j + 1) - rampedTest s ρ X N j| ≤ 2003 * C := by
  let w := commonCutoff s X
  let f := DS5Plan.reflectedProfile ρ X N
  have hY : 1 ≤ Y X := by unfold Y; omega
  have hw (j : ℕ) : |w j| ≤ 1 := by
    rw [abs_of_nonneg (cutoff_nonneg s X j)]
    exact cutoff_le_one s X j
  have hf (j : ℕ) : |f j| ≤ C := reflectedProfile_abs_le hN hC hρ j
  have hfVar := reflectedProfile_variation (lo := 0) (hi := Y X) hN hY hρ hVar
  change (∑ j ∈ Ico 0 (Y X), |f (j + 1) - f j|) ≤ 2 * C at hfVar
  have hwVar : ∑ j ∈ Ico 0 (Y X), |w (j + 1) - w j| ≤ 2000 := by
    calc
      _ ≤ ∑ _j ∈ Ico 0 (Y X), 1000 / x X := sum_le_sum fun j _ => cutoff_succ_bound s hX j
      _ = 2000 := by
        simp only [sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, Y, x, Nat.cast_mul, Nat.cast_ofNat]
        have hx : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.ne'
        field_simp
        norm_num
  have hpoint (j : ℕ) :
      |w (j + 1) * f (j + 1) - w j * f j| ≤
        |f (j + 1) - f j| + C * |w (j + 1) - w j| := by
    rw [show w (j + 1) * f (j + 1) - w j * f j =
      w (j + 1) * (f (j + 1) - f j) + (w (j + 1) - w j) * f j by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, mul_comm C]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hw _))
      (mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _))
  have hterm : |w (Y X) * f (Y X)| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw _)).trans (hf _)
  calc
    _ ≤ C + ∑ j ∈ Ico 0 (Y X), (|f (j + 1) - f j| + C * |w (j + 1) - w j|) :=
      add_le_add hterm (sum_le_sum fun j _ => hpoint j)
    _ ≤ 2003 * C := by
      rw [sum_add_distrib, ← mul_sum]
      linarith only [hfVar, mul_le_mul_of_nonneg_left hwVar hC]

/-- A uniform sharp-interval mean transfers through a trapezoid and the
reflected exact whole profile. -/
theorem ramped_signed_mean (s : Slot) {W ρ : DSWeight} {d : ℝ}
    (hW : DS5Plan.SubintervalMean W s.support d) (hρ : DS5Plan.ProfileRegular ρ)
    (η : ℝ) (hη : 0 < η) :
    sr2Eventually fun X => ∀ N ≤ Y X,
      |(∑ j ∈ Ioc 0 (Y X), W X j * rampedTest s ρ X N j) -
        d * (∑ j ∈ Ioc 0 (Y X), rampedTest s ρ X N j)| ≤ η * x X := by
  obtain ⟨C, hC, X₀, hX₀, hreg⟩ := hρ
  let δ := η / (2003 * C)
  have hδ : 0 < δ := by positivity
  obtain ⟨X₁, _, hmean⟩ := hW δ hδ
  refine ⟨max X₀ X₁, hX₀.trans (le_max_left ..), fun X hX N hN => ?_⟩
  have hXpos : 0 < X := by omega
  obtain ⟨hval, hvar⟩ := hreg X ((le_max_left ..).trans hX)
  let a (j : ℕ) := W X j - if j ∈ s.support X then d else 0
  have hpre (y : ℕ) (_ : 0 ≤ y) (hy : y ≤ Y X) :
      |∑ j ∈ Ioc 0 y, a j| ≤ δ * x X := by
    simp only [a, subinterval_mean_error]
    exact hmean X ((le_max_right ..).trans hX) 0 y (Nat.zero_le _) hy
  have hab := DoubleSieve3Gap.abel_bound_real a (rampedTest s ρ X N) (Nat.zero_le _) hpre
  have heq :
      ∑ j ∈ Ioc 0 (Y X), a j * rampedTest s ρ X N j =
        (∑ j ∈ Ioc 0 (Y X), W X j * rampedTest s ρ X N j) -
          d * (∑ j ∈ Ioc 0 (Y X), rampedTest s ρ X N j) := by
    simp only [a, sub_mul, sum_sub_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s.support X
    · simp [hj]
    · have hz : commonCutoff s X j = 0 := by
        by_contra h
        exact hj (cutoff_support s hXpos h)
      simp [hj, rampedTest, hz]
  rw [heq] at hab
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  refine hab.trans ((mul_le_mul_of_nonneg_left
    (rampedTest_abel_budget s hXpos hN hC.le hval hvar) (mul_nonneg hδ.le hx)).trans_eq ?_)
  dsimp [δ]
  field_simp

/-- The same uniform Abel estimate for the error in a residue class. -/
theorem ramped_signed_class (s : Slot) {W ρ : DSWeight} {t : ℝ}
    (hW : DS5Plan.classEstimate W t) (hρ : DS5Plan.ProfileRegular ρ)
    (H : DirichletLZerosOnLine) (p : DS5Plan.Params) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ N d : ℕ, N ≤ Y X →
      1 ≤ d → d ≤ srR₀ X p.primeSide →
      ‖(∑ j ∈ Ioc 0 (Y X), (if j ≡ N [MOD d] then dsWC W X j else 0) *
          (rampedTest s ρ X N j : ℂ)) -
        dens d N * (∑ j ∈ Ioc 0 (Y X), dsWC W X j * (rampedTest s ρ X N j : ℂ))‖ ≤
        C * x X ^ (1 - t / 2 + ε) := by
  obtain ⟨C, hC, X₀, hX₀, hreg⟩ := hρ
  obtain ⟨X₁, _, hclass⟩ := hW H p ε hε
  refine ⟨2003 * C, by positivity, max X₀ X₁, hX₀.trans (le_max_left ..), ?_⟩
  intro X hX N d hN hd hd'
  have hXpos : 0 < X := by omega
  obtain ⟨hval, hvar⟩ := hreg X ((le_max_left ..).trans hX)
  let a (j : ℕ) := (if j ≡ N [MOD d] then dsWC W X j else 0) - dsWC W X j * dens d N
  have hpre (y : ℕ) (_ : 0 ≤ y) (hy : y ≤ Y X) :
      ‖∑ j ∈ Ioc 0 y, a j‖ ≤ x X ^ (1 - t / 2 + ε) := by
    have heq : (∑ j ∈ Ioc 0 y, a j) =
        classSum (dsWC W X) 0 y d N - (dsMassIv W X 0 y : ℂ) * dens d N := by
      simp only [a, classSum, dsMassIv, Complex.ofReal_sum, sum_sub_distrib, sum_filter, sum_mul, dsWC]
    rw [heq]
    exact hclass X ((le_max_right ..).trans hX) d N 0 y hd hd' (Nat.zero_le _) hy
  have hab := DoubleSieve3Gap.abel_bound a (rampedTest s ρ X N) (Nat.zero_le _) hpre
  have heq : (∑ j ∈ Ioc 0 (Y X), a j * (rampedTest s ρ X N j : ℂ)) =
      (∑ j ∈ Ioc 0 (Y X), (if j ≡ N [MOD d] then dsWC W X j else 0) * (rampedTest s ρ X N j : ℂ)) -
        dens d N * ∑ j ∈ Ioc 0 (Y X), dsWC W X j * (rampedTest s ρ X N j : ℂ) := by
    simp only [a, sub_mul, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [heq] at hab
  exact hab.trans ((mul_le_mul_of_nonneg_left
    (rampedTest_abel_budget s hXpos hN hC.le hval hvar) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
      (mul_comm _ _))

end

end Goldbach.DS6
