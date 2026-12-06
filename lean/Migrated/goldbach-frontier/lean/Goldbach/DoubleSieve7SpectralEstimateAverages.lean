import Goldbach.DoubleSieve7Defs
import Goldbach.DoubleSieve5TypeI2ShellMoments

namespace Goldbach.DS7

open Finset

noncomputable section

theorem card_positive_multiples_le (M d : ℕ) (hd : 0 < d) :
    ((Icc 1 M).filter (fun n => d ∣ n)).card ≤ M / d := by
  have hc : ((Icc 1 M).filter (fun n => d ∣ n)).card ≤ (Icc 1 (M / d)).card := by
    refine card_le_card_of_injOn (· / d) ?_ ?_
    · intro n hn
      obtain ⟨hn, hdiv⟩ := mem_filter.mp hn
      have hN := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hN.1 hdiv) hd, Nat.div_le_div_right hN.2⟩
    · intro n hn n' hn' he
      change n / d = n' / d at he
      rw [← Nat.mul_div_cancel' (mem_filter.mp hn).2, ← Nat.mul_div_cancel' (mem_filter.mp hn').2, he]
  simpa [Nat.card_Icc] using hc

/-- By counting multiples, the sum of divisor weights shared with a fixed
integer is linear in the length of the summation range. -/
def commonDivisorWeight (h m : ℕ) : ℝ := ∑ d ∈ m.divisors.filter (fun d => d ∣ h), (d : ℝ)

theorem commonDivisorWeight_nonneg (h m : ℕ) : 0 ≤ commonDivisorWeight h m :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem sum_commonDivisorWeight_le (M m : ℕ) :
    (∑ h ∈ Icc 1 M, commonDivisorWeight h m) ≤ (M : ℝ) * (m.divisors.card : ℝ) := by
  simp only [commonDivisorWeight, sum_filter]
  rw [sum_comm, show (M : ℝ) * (m.divisors.card : ℝ) = ∑ _d ∈ m.divisors, (M : ℝ) by
    rw [sum_const, nsmul_eq_mul, mul_comm]]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hp := Nat.pos_of_mem_divisors hd
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_positive_multiples_le M d hp))
    (Nat.cast_nonneg _)).trans (by exact_mod_cast Nat.div_mul_le_self M d)

theorem gcd_le_commonDivisorWeight {h m : ℕ} (hm : 0 < m) : (h.gcd m : ℝ) ≤ commonDivisorWeight h m := by
  refine single_le_sum (fun d _ => Nat.cast_nonneg d) (mem_filter.mpr ⟨?_, Nat.gcd_dvd_left _ _⟩)
  exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm.ne'⟩

theorem sum_gcd_le {m : ℕ} (hm : 0 < m) (M : ℕ) :
    (∑ h ∈ Icc 1 M, (h.gcd m : ℝ)) ≤ (M : ℝ) * (m.divisors.card : ℝ) :=
  (sum_le_sum fun _ _ => gcd_le_commonDivisorWeight hm).trans (sum_commonDivisorWeight_le M m)

private theorem gcd_scale_bound {c m : ℕ} (hc : 0 < c) (hm : 0 < m) (n₁ n₂ : ℕ) :
    (c * n₁ * n₂).gcd m ≤ c * n₁.gcd m * n₂.gcd m := by
  have h (a b : ℕ) : (a * b).gcd m ≤ a.gcd m * b.gcd m := Nat.le_of_dvd
    (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hm) (Nat.gcd_pos_of_pos_right _ hm))
    (Nat.gcd_mul_left_dvd_mul_gcd _ _ _)
  calc
    _ ≤ (c * n₁).gcd m * n₂.gcd m := h _ _
    _ ≤ (c.gcd m * n₁.gcd m) * n₂.gcd m := Nat.mul_le_mul_right _ (h _ _)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.gcd_le_left _ hc))

/-- The gcd average needed after applying the spectral inequality to each
residual pair. The exponent is twice `1/4` before Cauchy–Schwarz. -/
theorem gcd_pair_spectral_average {c m N : ℕ} {I : Finset ℕ} {D : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hD₀ : 0 ≤ D) (hI : I ⊆ Icc 1 N)
    (hD : ∀ n ∈ I, (n.divisors.card : ℝ) ≤ D) :
    (∑ n₁ ∈ I, ∑ n₂ ∈ I, Real.sqrt (n₁.gcd n₂ : ℝ) * ((c * n₁ * n₂).gcd m : ℝ) ^ (1 / 4 : ℝ)) ≤
      (N : ℝ) ^ 2 * Real.sqrt D * (m.divisors.card : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ) := by
  let f (p : ℕ × ℕ) : ℝ := (p.1.gcd p.2 : ℝ)
  let g (p : ℕ × ℕ) : ℝ := ((c * p.1 * p.2).gcd m : ℝ) ^ (1 / 2 : ℝ)
  let P := I ×ˢ I
  have hg (p : ℕ × ℕ) : 0 ≤ g p := by dsimp [g]; positivity
  have hfg (n₁ n₂ : ℕ) : Real.sqrt (g (n₁, n₂)) = ((c * n₁ * n₂).gcd m : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp [g]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hsum_f : (∑ p ∈ P, f p) ≤ (N : ℝ) ^ 2 * D := by
    dsimp only [P]
    rw [sum_product, show (N : ℝ) ^ 2 * D = (N : ℝ) * ((N : ℝ) * D) by ring]
    calc
      _ ≤ ∑ _n ∈ I, (N : ℝ) * D := by
        refine sum_le_sum fun n hn => ?_
        have hn₀ := (mem_Icc.mp (hI hn)).1
        simp only [f, Nat.gcd_comm n]
        exact ((sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => Nat.cast_nonneg _)).trans
          (sum_gcd_le hn₀ N)).trans (mul_le_mul_of_nonneg_left (hD n hn) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard := card_le_card hI
        exact_mod_cast (show I.card ≤ N by simpa [Nat.card_Icc] using hcard)
  have hsum_g : (∑ p ∈ P, g p) ≤ (c : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) * m.divisors.card) ^ 2 := by
    let k := (c : ℝ) ^ (1 / 2 : ℝ)
    let G (n : ℕ) : ℝ := (n.gcd m : ℝ)
    have hG (n : ℕ) : (G n) ^ (1 / 2 : ℝ) ≤ G n :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_right _ hm))
        (by norm_num)).trans_eq (Real.rpow_one _)
    have hpoint (n₁ n₂ : ℕ) : g (n₁, n₂) ≤ k * G n₁ * G n₂ := calc
      _ ≤ ((c : ℝ) * G n₁ * G n₂) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by dsimp [g]; positivity)
          (by dsimp [G]; exact_mod_cast gcd_scale_bound hc hm n₁ n₂) (by norm_num)
      _ = k * (G n₁) ^ (1 / 2 : ℝ) * (G n₂) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by dsimp [G]; positivity) (by dsimp [G]; positivity),
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      _ ≤ _ := by dsimp [k, G] at *; gcongr <;> exact hG _
    have hGsum : (∑ n ∈ I, G n) ≤ (N : ℝ) * m.divisors.card :=
      (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => Nat.cast_nonneg _)).trans (sum_gcd_le hm N)
    dsimp only [P]
    rw [sum_product]
    calc
      _ ≤ ∑ n₁ ∈ I, ∑ n₂ ∈ I, k * G n₁ * G n₂ :=
        sum_le_sum (fun n₁ _ => sum_le_sum (fun n₂ _ => hpoint n₁ n₂))
      _ = k * (∑ n ∈ I, G n) ^ 2 := by
        simp_rw [← mul_sum]
        rw [← sum_mul, ← mul_sum]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [k]; positivity)
        exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hGsum 2
  have h₁ : Real.sqrt (∑ p ∈ P, f p) ≤ (N : ℝ) * Real.sqrt D := by
    refine (Real.sqrt_le_sqrt hsum_f).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have h₂ : Real.sqrt (∑ p ∈ P, g p) ≤ (c : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) * m.divisors.card) := by
    refine (Real.sqrt_le_sqrt hsum_g).trans_eq ?_
    rw [Real.sqrt_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow ((c : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  calc
    _ = ∑ p ∈ P, Real.sqrt (f p) * Real.sqrt (g p) := by
      dsimp only [P]
      rw [sum_product]
      simp only [f, hfg]
    _ ≤ Real.sqrt (∑ p ∈ P, f p) * Real.sqrt (∑ p ∈ P, g p) :=
      Real.sum_sqrt_mul_sqrt_le P (fun _ => Nat.cast_nonneg _) hg
    _ ≤ ((N : ℝ) * Real.sqrt D) * ((c : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) * m.divisors.card)) :=
      mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

theorem spectral_modulus_power {H F : ℝ} (hH : 0 < H) (hF : 0 < F) :
    let P := H / F ^ 2
    H * F ^ 4 * P ^ (1 / 2 : ℝ) = H ^ 2 * F ^ 2 * P ^ (-(1 / 2) : ℝ) := by
  dsimp only
  let P := H / F ^ 2
  have hP : 0 < P := div_pos hH (sq_pos_of_pos hF)
  change H * F ^ 4 * P ^ (1 / 2 : ℝ) = H ^ 2 * F ^ 2 * P ^ (-(1 / 2) : ℝ)
  have hs : H * F ^ 4 = H ^ 2 * F ^ 2 * P⁻¹ := by dsimp [P]; field_simp
  rw [hs, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hP]
  norm_num

theorem shortModulusRatio_lower {X : ℕ} {H F σ r : ℝ} (hx : 0 < x X) (hF : 0 < F)
    (hH : x X ^ (1 / 2 - 2 * r) / 2 ≤ H) (hshort : F ≤ x X ^ (1 / 4 - σ)) :
    x X ^ (2 * σ - 2 * r) / 2 ≤ H / F ^ 2 := by
  have hF₂ : F ^ 2 ≤ x X ^ (1 / 2 - 2 * σ) := calc
    _ ≤ (x X ^ (1 / 4 - σ)) ^ (2 : ℕ) := pow_le_pow_left₀ hF.le hshort 2
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; push_cast; congr 1; ring
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ x X ^ (1 / 2 - 2 * r) / 2).trans hH
  calc
    _ = (x X ^ (1 / 2 - 2 * r) / 2) / x X ^ (1 / 2 - 2 * σ) := by
      rw [div_right_comm, ← Real.rpow_sub hx]
      congr 2
      ring
    _ ≤ H / x X ^ (1 / 2 - 2 * σ) := div_le_div_of_nonneg_right hH (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left hH₀ (sq_pos_of_pos hF) hF₂

/-- Sum a per-pair spectral bound with the determinant and level gcd
factors. The resulting power of the modulus ratio is `-1/2`. -/
theorem sum_residualSpectralEstimate {c m N : ℕ} {I : Finset ℕ} {H F E D : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hH : 0 < H) (hF : 0 < F) (hE : 0 ≤ E) (hD₀ : 0 ≤ D)
    (hN : (N : ℝ) ≤ 2 * F) (hI : I ⊆ Icc 1 N) (hD : ∀ n ∈ I, (n.divisors.card : ℝ) ≤ D)
    (W : ℕ → ℕ → ℂ)
    (hW : ∀ n₁ ∈ I, ∀ n₂ ∈ I,
      ‖W n₁ n₂‖ ≤ (E * (H * F ^ 2 * (H / F ^ 2) ^ (1 / 2 : ℝ))) *
        (Real.sqrt (n₁.gcd n₂ : ℝ) * ((c * n₁ * n₂).gcd m : ℝ) ^ (1 / 4 : ℝ))) :
    (∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖W n₁ n₂‖) ≤
      4 * E * (H ^ 2 * F ^ 2 * (H / F ^ 2) ^ (-(1 / 2) : ℝ)) *
        Real.sqrt D * (m.divisors.card : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ) := by
  let P := H / F ^ 2
  let Q := E * (H * F ^ 2 * P ^ (1 / 2 : ℝ))
  have hQ : 0 ≤ Q := by dsimp [Q, P]; positivity
  have hpow : H * F ^ 4 * P ^ (1 / 2 : ℝ) = H ^ 2 * F ^ 2 * P ^ (-(1 / 2) : ℝ) :=
    spectral_modulus_power hH hF
  calc
    _ ≤ ∑ n₁ ∈ I, ∑ n₂ ∈ I, Q *
        (Real.sqrt (n₁.gcd n₂ : ℝ) * ((c * n₁ * n₂).gcd m : ℝ) ^ (1 / 4 : ℝ)) :=
      sum_le_sum (fun n₁ hn₁ => sum_le_sum (fun n₂ hn₂ => hW n₁ hn₁ n₂ hn₂))
    _ ≤ Q * ((N : ℝ) ^ 2 * Real.sqrt D * (m.divisors.card : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ)) := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (gcd_pair_spectral_average hc hm hD₀ hI hD) hQ
    _ ≤ Q * ((2 * F) ^ 2 * Real.sqrt D * (m.divisors.card : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = 4 * E * (H * F ^ 4 * P ^ (1 / 2 : ℝ)) * Real.sqrt D * (m.divisors.card : ℝ) *
        (c : ℝ) ^ (1 / 4 : ℝ) := by dsimp [Q]; ring
    _ = _ := by rw [hpow]

end

end Goldbach.DS7
