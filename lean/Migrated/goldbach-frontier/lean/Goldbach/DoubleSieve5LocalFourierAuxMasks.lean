import Goldbach.DoubleSieve5Defs
import Goldbach.Linnik4ModelAuxGap
import Goldbach.SieveRangeLevelsAuxFourier

/-! Counting and Ramanujan coefficient bounds for a principal exact-gcd stratum. -/

namespace Goldbach.DoubleSieve5LocalFourier

open Finset DS5Plan
open scoped Classical

noncomputable section

/-- The number of retained atoms scales with the divided dyad. -/
theorem masked_dyad_card_le (X d : ℕ) {D : ℝ} (hD : 0 ≤ D) (hd : 0 < d)
    {s : Finset ℕ} (hs : s ⊆ dyad X D) (hdiv : ∀ n ∈ s, d ∣ n) :
    (s.card : ℝ) ≤ 2 * (D / d) := by
  have hsub : s ⊆ (Icc 1 ⌊2 * D⌋₊).filter (fun n => d ∣ n) := by
    intro n hn
    obtain ⟨hint, _, hn'⟩ := Finset.mem_filter.mp (hs hn)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hint).1,
      (Nat.le_floor_iff (by positivity)).mpr hn'.le⟩, hdiv n hn⟩
  calc
    _ ≤ (((Icc 1 ⌊2 * D⌋₊).filter (fun n => d ∣ n)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    _ = (⌊2 * D⌋₊ / d : ℕ) := by rw [ModelMajor.card_filter_dvd_Icc _ _ hd]
    _ ≤ (⌊2 * D⌋₊ : ℝ) / d := Nat.cast_div_le
    _ ≤ (2 * D) / d := div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ = _ := by ring

/-- The divisor product times the reduced Ramanujan denominator absorbs the original modulus,
up to the existing divisor budget. -/
theorem principal_ramanujan_bound {X₀ X q D : ℕ} {η : ℝ} (hX : 3 ≤ X)
    (hXX₀ : X₀ ≤ X)
    (hdiv : ∀ N : ℕ, X₀ ≤ N → ∀ n : ℕ, 1 ≤ n → n ≤ 4 * N →
      (n.divisors.card : ℝ) ≤ x N ^ η)
    (hq : 0 < q) (hqX : q ≤ Q X) (hD : 0 < D) :
    let h := q / q.gcd D
    ‖((srMu h / (Nat.totient h : ℝ) : ℝ) : ℂ)‖ ≤
      (D : ℝ) * x X ^ η / q := by
  let g := q.gcd D
  let h := q / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have hgq : g ∣ q := Nat.gcd_dvd_left _ _
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hq hgq) hg
  have hq' : g * h = q := Nat.mul_div_cancel_left' hgq
  have hqR : (q : ℝ) = (g : ℝ) * h := by exact_mod_cast hq'.symm
  have hgD : (g : ℝ) ≤ D := by exact_mod_cast Nat.le_of_dvd hD (Nat.gcd_dvd_right q D)
  have hX1 : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hQ : Q X ≤ X := by
    unfold Q
    apply Nat.floor_le_of_le
    have h := Real.sq_sqrt (zero_le_one.trans hX1)
    change Real.sqrt (x X) ≤ x X
    by_contra! hh
    nlinarith [Real.sqrt_nonneg (x X), mul_pos (sub_pos.mpr hh)
      (show 0 < Real.sqrt (x X) + x X by positivity)]
  have hhX : h ≤ 4 * X :=
    (Nat.div_le_self q g).trans (hqX.trans (hQ.trans (by omega)))
  have hτ := hdiv X hXX₀ h hh hhX
  have hφ : 0 < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hφτ : (h : ℝ) ≤ (h.divisors.card : ℝ) * (Nat.totient h : ℝ) := by
    exact_mod_cast Linnik4Model.le_card_divisors_mul_totient h hh
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  change ‖((srMu h / (Nat.totient h : ℝ) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hφ]
  calc
    _ ≤ 1 / (Nat.totient h : ℝ) :=
      div_le_div_of_nonneg_right (SieveRangePieces.abs_mu_le_one h) hφ.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ hφ hqpos, one_mul, hqR]
      calc
        _ ≤ (g : ℝ) * ((h.divisors.card : ℝ) * (Nat.totient h : ℝ)) :=
          mul_le_mul_of_nonneg_left hφτ (by positivity)
        _ = ((g : ℝ) * h.divisors.card) * (Nat.totient h : ℝ) := by ring
        _ ≤ ((D : ℝ) * x X ^ η) * (Nat.totient h : ℝ) := by
          gcongr

end

end Goldbach.DoubleSieve5LocalFourier
