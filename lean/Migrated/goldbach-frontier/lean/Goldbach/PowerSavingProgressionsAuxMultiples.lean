import Goldbach.PowerSavingDefs

/-! Rounding the detector parameters and counting products of a quotient and a multiple. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace PowerSavingProgressions

lemma xi_pos (p : PSExponents) : 0 < ξ p := div_pos p.s_pos (by norm_num)

lemma eventually_rpow_gt (C exponent : ℝ) (hC : 0 ≤ C) (he : 0 < exponent) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → C < x X ^ exponent := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ exponent⁻¹)
  refine ⟨max 3 n, le_max_left _ _, fun X hX => ?_⟩
  have hle : (n : ℝ) ≤ x X := Nat.cast_le.mpr ((le_max_right 3 n).trans hX)
  exact (Real.rpow_inv_lt_iff_of_pos hC (Nat.cast_nonneg X) he).mp (hn.trans_le hle)

private lemma rpow_ratio {X : ℕ} (hx : 0 < x X) (p : PSExponents) :
    Dv X p / v X p = x X ^ (21 * ξ p) := by
  unfold Dv v
  rw [← Real.rpow_sub hx]
  congr 1
  ring

private lemma lambda_eq {X : ℕ} (hx : 0 < x X) (p : PSExponents) :
    Λ X p = 2 * x X ^ (21 * ξ p) := by
  rw [← rpow_ratio hx p]
  unfold Λ
  ring

private lemma omega_eq {X : ℕ} (hx : 0 < x X) (p : PSExponents) :
    ω X p = 1 / (4 * x X ^ (21 * ξ p)) := by
  have hDv : 0 < Dv X p := Real.rpow_pos_of_pos hx _
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  rw [← rpow_ratio hx p]
  unfold ω
  field_simp

private lemma one_le_detector_power {X : ℕ} (hx : 1 ≤ x X) (p : PSExponents) :
    1 ≤ x X ^ (21 * ξ p) := Real.one_le_rpow hx (by linarith only [xi_pos p])

lemma omega_bounds {X : ℕ} (hx : 1 ≤ x X) (p : PSExponents) :
    0 < ω X p ∧ ω X p ≤ 1 := by
  have ht := one_le_detector_power hx p
  rw [omega_eq (zero_lt_one.trans_le hx) p]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [ht]

lemma detector_length_bounds {X : ℕ} (hx : 1 ≤ x X) (p : PSExponents) :
    32 * x X ^ (21 * ξ p) ≤ (K X p : ℝ) ∧
      (K X p : ℝ) ≤ 33 * x X ^ (21 * ξ p) := by
  have ht := one_le_detector_power hx p
  have harg : 8 / ω X p = 32 * x X ^ (21 * ξ p) := by
    rw [omega_eq (zero_lt_one.trans_le hx) p, div_div_eq_mul_div, div_one]
    ring
  unfold K detectorLength
  rw [harg]
  refine ⟨Nat.le_ceil _, ?_⟩
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 32 * x X ^ (21 * ξ p))
  linarith only [ht, h]

lemma eventually_grid_spacing (p : PSExponents) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → 2 * K X p * X < P X := by
  have hp := p.margin
  rw [rangeGap] at hp
  have he : 0 < 1 - 21 * ξ p := by
    dsimp [ξ, s]
    linarith only [hp, p.c_pos]
  obtain ⟨X₁, hX₁, hpower⟩ := eventually_rpow_gt 66 _ (by norm_num) he
  refine ⟨X₁, hX₁, fun X hX => ?_⟩
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hK := (detector_length_bounds hx p).2
  have hlt : 66 * x X ^ (21 * ξ p) < x X := by
    calc
      _ < x X ^ (1 - 21 * ξ p) * x X ^ (21 * ξ p) :=
        mul_lt_mul_of_pos_right (hpower X hX) (Real.rpow_pos_of_pos hx₀ _)
      _ = _ := by rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]
  have hcast : 2 * (K X p : ℝ) * x X < (P X : ℝ) := calc
    _ ≤ (66 * x X ^ (21 * ξ p)) * x X := by
      apply mul_le_mul_of_nonneg_right _ hx₀.le
      linarith only [hK]
    _ < x X * x X := mul_lt_mul_of_pos_right hlt hx₀
    _ ≤ _ := by
      simp only [P, x, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
      nlinarith only [sq_nonneg (X : ℝ)]
  change 2 * (K X p : ℝ) * (X : ℝ) < (P X : ℝ) at hcast
  exact_mod_cast hcast

private lemma eventual_multiple_scale (p : PSExponents) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → 1056 < x X ^ (r p - 42 * ξ p) := by
  refine eventually_rpow_gt 1056 _ (by norm_num) ?_
  have hp := p.margin
  rw [rangeGap] at hp
  dsimp [r, u, a, c, ξ, s]
  linarith only [hp, p.c_pos, p.c_lt]

private lemma multiple_count_bounds {X N : ℕ} {p : PSExponents}
    (hx : 1 ≤ x X) (hN : 1 ≤ N) (hNr : x X ^ r p ≤ (N : ℝ))
    (hpower : 1056 < x X ^ (r p - 42 * ξ p)) :
    (N : ℝ) * x X ^ (-42 * ξ p) / 1056 ≤ (J X N p : ℝ) ∧
      J X N p ≤ N ∧ (J X N p : ℝ) * fineWidth X N p ≤ Δ X p := by
  have hx₀ := zero_lt_one.trans_le hx
  have hn₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht := one_le_detector_power hx p
  obtain ⟨hKlower, hKupper⟩ := detector_length_bounds hx p
  have hk₁ : 1 ≤ (K X p : ℝ) := by linarith only [hKlower, ht]
  have hk₀ := zero_lt_one.trans_le hk₁
  have hΛ : Λ X p = 2 * x X ^ (21 * ξ p) := lambda_eq hx₀ p
  have hΛ₁ : 1 ≤ Λ X p := by rw [hΛ]; linarith only [ht]
  have hΛ₀ := zero_lt_one.trans_le hΛ₁
  let q : ℝ := Δ X p * (N : ℝ) / Λ X p
  have hqeq : q = (N : ℝ) / (8 * (K X p : ℝ) * Λ X p) := by
    dsimp [q, Δ, detectorWidth]
    field_simp
  have hq₀ : 0 ≤ q := by rw [hqeq]; positivity
  have hden : 8 * (K X p : ℝ) * Λ X p ≤ 528 * x X ^ (42 * ξ p) := calc
    _ ≤ 8 * (33 * x X ^ (21 * ξ p)) * (2 * x X ^ (21 * ξ p)) := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKupper (by norm_num)) (by positivity)
    _ = _ := by
      rw [show 42 * ξ p = 21 * ξ p + 21 * ξ p by ring, Real.rpow_add hx₀]
      ring
  have hqle : (N : ℝ) * x X ^ (-42 * ξ p) / 528 ≤ q := calc
    _ = (N : ℝ) / (528 * x X ^ (42 * ξ p)) := by
      rw [show -42 * ξ p = -(42 * ξ p) by ring, Real.rpow_neg hx₀.le]
      field_simp
    _ ≤ q := by
      rw [hqeq]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
  have hlarge : 1056 < (N : ℝ) * x X ^ (-42 * ξ p) := by
    have hh := mul_le_mul_of_nonneg_right hNr (Real.rpow_nonneg hx₀.le (-42 * ξ p))
    rw [← Real.rpow_add hx₀, show r p + -42 * ξ p = r p - 42 * ξ p by ring] at hh
    exact hpower.trans_le hh
  have hfloor : (J X N p : ℝ) ≤ q := Nat.floor_le hq₀
  have hfloorLower : q / 2 ≤ (J X N p : ℝ) := by
    have h := Nat.lt_floor_add_one q
    change q < (J X N p : ℝ) + 1 at h
    linarith only [hqle, hlarge, h]
  have hqN : q ≤ (N : ℝ) := by
    rw [hqeq]
    have h := mul_le_mul hk₁ hΛ₁ zero_le_one hk₀.le
    apply div_le_self (Nat.cast_nonneg _)
    linarith only [h]
  refine ⟨by linarith only [hqle, hfloorLower], Nat.cast_le.mp (hfloor.trans hqN), ?_⟩
  unfold fineWidth
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hn₀).mpr ((le_div_iff₀ hΛ₀).mp hfloor)

lemma card_le_image_mul {ι κ : Type*} [DecidableEq κ] (S : Finset ι)
    (f : ι → κ) (C : ℝ)
    (hC : ∀ y ∈ S.image f, ((S.filter (fun t => f t = y)).card : ℝ) ≤ C) :
    (S.card : ℝ) ≤ ((S.image f).card : ℝ) * C := by
  calc
    _ = ∑ y ∈ S.image f, ((S.filter (fun t => f t = y)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image f S
    _ ≤ ∑ _ ∈ S.image f, C := sum_le_sum hC
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private lemma witnesses_multiple (modulus : ℕ) (Θ : Finset ℕ) (h : ℤ) (j : ℕ)
    {width largerWidth : ℝ} (hwidth : (j : ℝ) * width ≤ largerWidth) :
    witnessCount modulus Θ h width ≤ witnessCount modulus Θ ((j : ℤ) * h) largerWidth := by
  unfold witnessCount
  apply card_le_card
  intro k hk
  obtain ⟨hkΘ, hkdist⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hkΘ, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, mul_assoc]
  unfold torusDist
  apply (round_le _ ((j : ℤ) * round ((h : ℝ) * gridPoint modulus k))).trans
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
  exact (mul_le_mul_of_nonneg_left hkdist (Nat.cast_nonneg j)).trans hwidth

end PowerSavingProgressions

open PowerSavingProgressions

/-- Round the multiple count and bound collisions by divisors of the absolute product. -/
theorem ps_multiples_of (hDiv : ps_divisor_budget) : ps_multiples := by
  intro p
  obtain ⟨Xdiv, hXdiv, hdiv⟩ := hDiv p
  obtain ⟨Xscale, hXscale, hscale⟩ := eventual_multiple_scale p
  refine ⟨max Xdiv Xscale, by omega, ?_⟩
  intro X hX A T Θ _ hT _ hquot
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hscaleX := hscale X (by omega)
  obtain ⟨hJlower, hJN, hJw⟩ := multiple_count_bounds hx hT.2.1 hT.2.2.2.1 hscaleX
  refine ⟨hJlower, ?_⟩
  let H := commonQuotients X A T.N Θ p
  let periods := periodSet (P X) X Θ (ω X p)
  let S := Icc 1 (J X T.N p) ×ˢ H
  let product (q : ℕ × ℤ) : ℤ := (q.1 : ℤ) * q.2
  let U := S.image product
  have hwidth : 0 ≤ fineWidth X T.N p := by
    unfold fineWidth Λ Dv v x
    positivity
  have hprod (y : ℤ) (hy : y ∈ U) : y ≠ 0 ∧ |y| ≤ (X : ℤ) ∧ y ∈ periods := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    obtain ⟨hj, hh⟩ := mem_product.mp hq
    obtain ⟨hh₀, hhX, hw⟩ := hquot q.2 hh
    have hj₀ : (0 : ℤ) < q.1 := by have := (mem_Icc.mp hj).1; omega
    have hjJ : q.1 ≤ J X T.N p := (mem_Icc.mp hj).2
    have hjN : (q.1 : ℤ) ≤ T.N := by exact_mod_cast hjJ.trans hJN
    have hb : |product q| ≤ (X : ℤ) := calc
      _ = (q.1 : ℤ) * |q.2| := by
        dsimp only [product]
        rw [abs_mul, abs_of_pos hj₀]
      _ ≤ (T.N : ℤ) * |q.2| := mul_le_mul_of_nonneg_right hjN (abs_nonneg _)
      _ ≤ _ := by simpa only [mul_comm] using hhX
    refine ⟨mul_ne_zero hj₀.ne' hh₀, hb, mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp hb), ?_⟩⟩
    have hjw := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjJ) hwidth).trans hJw
    exact hw.trans (Nat.cast_le.mpr (witnesses_multiple (P X) Θ q.2 q.1 hjw))
  have hcollision : (S.card : ℝ) ≤ (U.card : ℝ) * Dv X p := by
    refine card_le_image_mul S product (Dv X p) (fun y hy => ?_)
    obtain ⟨hy₀, hyX, _⟩ := hprod y hy
    have hn₀ : 0 < y.natAbs := Int.natAbs_pos.mpr hy₀
    have hnX : y.natAbs ≤ X := by
      have : (y.natAbs : ℤ) ≤ X := by rwa [Int.natCast_natAbs]
      exact_mod_cast this
    have hcard : (S.filter (fun q => product q = y)).card ≤ y.natAbs.divisors.card := by
      refine card_le_card_of_injOn Prod.fst (fun q hq => ?_) (fun q hq q' hq' he => ?_)
      · have he := (mem_filter.mp hq).2
        exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp ⟨q.2, he.symm⟩, hn₀.ne'⟩
      · have hqprod : (q.1 : ℤ) * q.2 = y := (mem_filter.mp hq).2
        have hq'prod : (q'.1 : ℤ) * q'.2 = y := (mem_filter.mp hq').2
        have hq₀ : (q.1 : ℤ) ≠ 0 := by
          intro h
          rw [h, zero_mul] at hqprod
          exact hy₀ hqprod.symm
        refine Prod.ext he (mul_left_cancel₀ hq₀ ?_)
        rw [hqprod, he, hq'prod]
    exact (Nat.cast_le.mpr hcard).trans ((hdiv X (by omega) y.natAbs hn₀ (by omega)).1)
  have hcardS : S.card = H.card * J X T.N p := by
    simp [S, Nat.card_Icc, mul_comm]
  change (H.card : ℝ) * (J X T.N p : ℝ) ≤ Dv X p * periods.card
  rw [← Nat.cast_mul, ← hcardS]
  exact hcollision.trans (by
    rw [mul_comm (Dv X p)]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (fun y hy => (hprod y hy).2.2))) (by unfold Dv; positivity))

end
end Goldbach
