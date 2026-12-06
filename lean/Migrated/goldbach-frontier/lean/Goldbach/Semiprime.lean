import Goldbach.SemiprimeClosing
import Goldbach.SemiprimeGap

/-! Theorem S for sums and its dyadic small-factor corollary. -/

namespace Goldbach

open Finset Semiprime
open scoped Classical

/-- The exceptional-set estimate with the product restricted to `(X / 4, X / 2]`. -/
theorem goldbach_semiprime_exceptional_interval (H : DirichletLZerosOnLine) (γ : ℝ)
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (θ : ℝ) (hθ : γ < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((semiprimeIntervalFailures γ X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  let p : SemiprimeParams := ⟨γ, min θ ((γ + 1 / 2) / 2), hγ,
    lt_min hθ (by linarith only [hγ']), (min_le_right _ _).trans_lt (by linarith only [hγ'])⟩
  have haθ : p.a ≤ θ := min_le_left _ _
  obtain ⟨Xn, hXn, hno⟩ := no_subset H p
  obtain ⟨Xg, _, hgap⟩ := failure_gap H p
  refine GeneralTargets.dyadic_bound_of_eventually (B := semiprimeIntervalFailures γ) (C := 1)
    (X₁ := max Xn Xg) (fun _ => filter_subset _ _) (by linarith only [hθ, hγ]) zero_lt_one ?_
  intro X hX hlarge
  have hcard : (semiprimeIntervalFailures γ X).card < ⌈x X ^ p.a⌉₊ := by
    by_contra! hge
    obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq hge
    apply hno X (by omega) A
    refine ⟨hA.trans (filter_subset _ _), hcard, -1, by norm_num, ?_⟩
    intro n hn
    have h := hgap X (by omega) n (hA hn)
    linarith only [h]
  rw [one_mul]
  exact (Nat.lt_ceil.mp hcard).le.trans
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) haθ)

/-- The unrestricted dyadic exceptional-set estimate for a prime plus a product of two primes. -/
theorem goldbach_semiprime_exceptional (H : DirichletLZerosOnLine) (γ : ℝ)
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (θ : ℝ) (hθ : γ < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((semiprimeFailures γ X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  obtain ⟨C, hC, h⟩ := goldbach_semiprime_exceptional_interval H γ hγ hγ' θ hθ
  refine ⟨C, hC, fun X hX => ?_⟩
  have hincl : semiprimeFailures γ X ⊆ semiprimeIntervalFailures γ X := by
    intro n hn
    obtain ⟨hi, heven, hfail⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hi, heven, ?_⟩
    rintro ⟨p, q₁, q₂, hp, hq₁, hq₂, heq, hlo, hhi, _⟩
    exact hfail ⟨p, q₁, q₂, hp, hq₁, hq₂, heq, hlo, hhi⟩
  exact (Nat.cast_le.mpr (card_le_card hincl)).trans (h X hX)

/-- Outside `O(X^ε)` dyadic exceptions, one of the two factors can be chosen at most `n^ε`. -/
theorem goldbach_semiprime_small_factor (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((semiprimeSmallFactorFailures ε X).card : ℝ) ≤ C * (X : ℝ) ^ ε := by
  let γ := if ε < 1 then ε / 2 else 1 / 4
  have hγ : 0 < γ := by
    dsimp [γ]
    split_ifs <;> linarith only [hε]
  have hγ' : γ < 1 / 2 := by
    dsimp [γ]
    split_ifs with h
    · linarith only [h]
    · norm_num
  have hγε : γ < ε := by
    dsimp [γ]
    split_ifs with h
    · linarith only [hε]
    · linarith only [le_of_not_gt h]
  obtain ⟨C, hC, hcount⟩ := goldbach_semiprime_exceptional H γ hγ hγ' ε hγε
  obtain ⟨X₁, _, hlarge⟩ := ps_log_budget_of 4 (ε - γ) 0 (sub_pos.mpr hγε)
  refine GeneralTargets.dyadic_bound_of_eventually (B := semiprimeSmallFactorFailures ε) (X₁ := X₁)
    (fun _ => filter_subset _ _) hε.le hC ?_
  intro X hX hX₁
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hsize : 2 * (semiprimeZ γ X : ℝ) ≤ x X ^ ε := calc
    _ ≤ 4 * x X ^ γ := by linarith only [(z_bounds (X := X) (by omega) hγ.le).2]
    _ ≤ x X ^ (ε - γ) * x X ^ γ := mul_le_mul_of_nonneg_right (by simpa using hlarge X hX₁) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  have hincl : semiprimeSmallFactorFailures ε X ⊆ semiprimeFailures γ X := by
    intro n hn
    obtain ⟨hi, heven, hfail⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hi, heven, ?_⟩
    rintro ⟨p, q₁, q₂, hp, hq₁, hq₂, heq, _, hhi⟩
    have hlo : x X ≤ (n : ℝ) := Nat.cast_le.mpr (mem_Icc.mp hi).1
    exact hfail ⟨p, q₁, q₂, hp, hq₁, hq₂, heq, (Nat.cast_lt.mpr hhi).le.trans
      (by push_cast; exact hsize.trans (Real.rpow_le_rpow hx.le hlo hε.le))⟩
  exact (Nat.cast_le.mpr (card_le_card hincl)).trans (hcount X hX)

end Goldbach

#check Goldbach.goldbach_semiprime_exceptional
#check Goldbach.goldbach_semiprime_exceptional_interval
#check Goldbach.goldbach_semiprime_small_factor
