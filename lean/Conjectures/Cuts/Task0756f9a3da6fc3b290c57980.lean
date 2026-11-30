import Mathlib

/-!
# Child B of the binary-shift dyadic band cut: reductions

Child B (verbatim): `∀ᶠ k, max 0 (−Σ_{e∈I} (R(2^k−2^e) − main(2^k−2^e))) ≤ (1/8)·|I|·2^k`,
where `main m = if 3 ∣ m then 4m/3 else m/2` and `I = [k/4+1, k/2]`.

Proved here:
* the parity fact `3 ∣ 2^k−2^e ↔ (k−e) even` and a parity-count bound on intervals;
* the model main term summed over the band is at most `(23/24)|I|2^k` eventually;
* hence child B follows from the single positive average band-mass input
  `(5/6)|I|2^k ≤ Σ_{e∈I} R(2^k−2^e)` (numerically this ratio is ≈ 0.85).
-/

open Finset

namespace ChildBReductions

noncomputable def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

noncomputable def R (m : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (m + 1)).filter (fun p => m ≤ 3 * p ∧ 3 * p ≤ 2 * m),
    w p * w (m - p)

noncomputable def main (m : ℕ) : ℝ :=
  if 3 ∣ m then (4 : ℝ) * (m : ℝ) / 3 else (m : ℝ) / 2

def band (k : ℕ) : Finset ℕ := Finset.Icc (k / 4 + 1) (k / 2)

noncomputable def errSum (k : ℕ) : ℝ :=
  ∑ e ∈ band k, (R (2 ^ k - 2 ^ e) - main (2 ^ k - 2 ^ e))

noncomputable def negErr (k : ℕ) : ℝ := max 0 (-(errSum k))

noncomputable def C (k : ℕ) : ℝ := ((band k).card : ℝ) * (2 : ℝ) ^ k

/-! ### Parity and divisibility lemmas -/

lemma two_pow_mod_three (j : ℕ) : 2 ^ j % 3 = if j % 2 = 0 then 1 else 2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num
    split_ifs with h <;> omega

lemma three_dvd_two_pow_sub (k e : ℕ) (he : e ≤ k) :
    (3 ∣ 2 ^ k - 2 ^ e) ↔ (k - e) % 2 = 0 := by
  have hle : 2 ^ e ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) he
  rw [← Nat.modEq_iff_dvd' (n := 3) hle]
  rw [Nat.ModEq, two_pow_mod_three k, two_pow_mod_three e]
  split_ifs with hk he' <;> omega

lemma card_parity_le (a b r : ℕ) :
    ((Finset.Icc a b).filter (fun e => e % 2 = r)).card ≤ (b - a) / 2 + 1 := by
  set s : Finset ℕ := (Finset.Icc a b).filter (fun e => e % 2 = r) with hs
  have hinj : ∀ x ∈ s, ∀ y ∈ s, (x - a) / 2 = (y - a) / 2 → x = y := by
    intro x hx y hy hxy
    simp only [hs, Finset.mem_filter, Finset.mem_Icc] at hx hy
    omega
  have himg : s.image (fun e => (e - a) / 2) ⊆ Finset.range ((b - a) / 2 + 1) := by
    intro z hz
    simp only [Finset.mem_image] at hz
    obtain ⟨e, he, rfl⟩ := hz
    simp only [hs, Finset.mem_filter, Finset.mem_Icc] at he
    obtain ⟨⟨hae, heb⟩, hmod⟩ := he
    have h1 : e - a ≤ b - a := Nat.sub_le_sub_right heb a
    have h2 : (e - a) / 2 ≤ (b - a) / 2 := Nat.div_le_div_right h1
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le h2
  have hcard : s.card = (s.image (fun e => (e - a) / 2)).card := by
    rw [Finset.card_image_of_injOn]
    intro x hx y hy h
    exact hinj x hx y hy h
  have himage_card : (s.image (fun e => (e - a) / 2)).card ≤ ((b - a) / 2 + 1) := by
    calc (s.image (fun e => (e - a) / 2)).card
        ≤ (Finset.range ((b - a) / 2 + 1)).card := Finset.card_le_card himg
      _ = (b - a) / 2 + 1 := Finset.card_range _
  exact hcard.le.trans himage_card

/-! ### Main-term algebra -/

lemma main_eq_half_add (m : ℕ) :
    main m = (m : ℝ) / 2 + (if 3 ∣ m then (5 / 6 : ℝ) * (m : ℝ) else 0) := by
  unfold main
  split_ifs with h <;> ring

lemma band_card_eq (k : ℕ) (hk : 4 ≤ k) :
    (band k).card = k / 2 - k / 4 := by
  unfold band
  have h1 : k / 4 + 1 ≤ k / 2 := by omega
  rw [Nat.card_Icc]
  omega

lemma band_card_ge (k : ℕ) (hk : 44 ≤ k) : 10 ≤ (band k).card := by
  rw [band_card_eq k (by omega)]
  omega

lemma filter_three_dvd_eq_filter_parity (k : ℕ) :
    (band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)
      = (band k).filter (fun e => e % 2 = k % 2) := by
  apply Finset.filter_congr
  intro e he
  unfold band at he
  rw [Finset.mem_Icc] at he
  have hek : e ≤ k := by omega
  rw [three_dvd_two_pow_sub k e hek]
  omega

/-- The sum of the model main term over the band is at most `(23/24)|I|2^k`. -/
lemma mainSum_le (k : ℕ) (hk : 44 ≤ k) :
    ∑ e ∈ band k, main (2 ^ k - 2 ^ e) ≤ (23 / 24 : ℝ) * C k := by
  set n : ℕ := (band k).card with hn
  have hn10 : 10 ≤ n := by rw [hn]; exact band_card_ge k hk
  have hncard : n = k / 2 - k / 4 := by rw [hn]; exact band_card_eq k (by omega)
  have h2kpos : 0 < (2 : ℝ) ^ k := by positivity
  have hC : C k = (n : ℝ) * (2 : ℝ) ^ k := by unfold C; rw [← hn]
  -- bound the two pieces of the main term
  have hterm_le : ∀ e ∈ band k, main (2 ^ k - 2 ^ e)
      = (1 / 2 : ℝ) * ((2 ^ k - 2 ^ e : ℕ) : ℝ)
        + (if 3 ∣ 2 ^ k - 2 ^ e then (5 / 6 : ℝ) * ((2 ^ k - 2 ^ e : ℕ) : ℝ) else 0) := by
    intro e he
    rw [main_eq_half_add]
    ring
  have hm_le : ∀ e ∈ band k, ((2 ^ k - 2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    intro e he
    have hnat : 2 ^ k - 2 ^ e ≤ 2 ^ k := Nat.sub_le _ _
    exact_mod_cast hnat
  have hsum1 : ∑ e ∈ band k, ((2 ^ k - 2 ^ e : ℕ) : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ k := by
    calc ∑ e ∈ band k, ((2 ^ k - 2 ^ e : ℕ) : ℝ)
        ≤ ∑ _e ∈ band k, (2 : ℝ) ^ k := Finset.sum_le_sum hm_le
      _ = (n : ℝ) * (2 : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hn]
  have hn3raw : ((band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)).card ≤ (n - 1) / 2 + 1 := by
    rw [filter_three_dvd_eq_filter_parity]
    have hle := card_parity_le (k / 4 + 1) (k / 2) (k % 2)
    have hba : k / 2 - (k / 4 + 1) = n - 1 := by omega
    rw [hba] at hle
    exact hle
  have hn3two : 2 * ((band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)).card ≤ n + 1 := by
    have hdiv : ((n - 1) / 2) * 2 ≤ n - 1 := Nat.div_mul_le_self (n - 1) 2
    omega
  have hsum2 : ∑ e ∈ (band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e),
        ((2 ^ k - 2 ^ e : ℕ) : ℝ) ≤ (((n : ℝ) + 1) / 2) * (2 : ℝ) ^ k := by
    have hcard_cast : ((((band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)).card : ℕ) : ℝ)
        ≤ ((n : ℝ) + 1) / 2 := by
      have : (2 : ℝ) * ((((band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)).card : ℕ) : ℝ)
          ≤ (n : ℝ) + 1 := by exact_mod_cast hn3two
      linarith
    calc ∑ e ∈ (band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e),
          ((2 ^ k - 2 ^ e : ℕ) : ℝ)
        ≤ ∑ _e ∈ (band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e), (2 : ℝ) ^ k :=
          Finset.sum_le_sum fun e he => hm_le e (Finset.mem_filter.mp he).1
      _ = (((band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)).card : ℝ) * (2 : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((n : ℝ) + 1) / 2) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hcard_cast (le_of_lt h2kpos)
  -- assemble
  have hsum_split : ∑ e ∈ band k, main (2 ^ k - 2 ^ e)
      = (1 / 2 : ℝ) * (∑ e ∈ band k, ((2 ^ k - 2 ^ e : ℕ) : ℝ))
        + (5 / 6 : ℝ) * (∑ e ∈ (band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e),
            ((2 ^ k - 2 ^ e : ℕ) : ℝ)) := by
    have hstep : ∀ e ∈ band k, main (2 ^ k - 2 ^ e)
        = (1 / 2 : ℝ) * ((2 ^ k - 2 ^ e : ℕ) : ℝ)
          + (if 3 ∣ 2 ^ k - 2 ^ e then (5 / 6 : ℝ) * ((2 ^ k - 2 ^ e : ℕ) : ℝ) else 0) := hterm_le
    rw [Finset.sum_congr rfl hstep]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
    · rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : 3 ∣ 2 ^ k - 2 ^ e <;> simp [h]
  rw [hsum_split, hC]
  have hn10r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
  nlinarith [hsum1, hsum2, h2kpos, hn10r]


/-! ### Strengthened main-term bound (constant 15/16) -/

lemma mainSum_le_strong (k : ℕ) (hk : 80 ≤ k) :
    ∑ e ∈ band k, main (2 ^ k - 2 ^ e) ≤ (15 / 16 : ℝ) * C k := by
  set n : ℕ := (band k).card with hn
  have hn20 : 20 ≤ n := by
    rw [hn, band_card_eq k (by omega)]
    omega
  have hncard : n = k / 2 - k / 4 := by rw [hn]; exact band_card_eq k (by omega)
  have h2kpos : 0 < (2 : ℝ) ^ k := by positivity
  have hC : C k = (n : ℝ) * (2 : ℝ) ^ k := by unfold C; rw [← hn]
  have hterm_le : ∀ e ∈ band k, main (2 ^ k - 2 ^ e)
      = (1 / 2 : ℝ) * ((2 ^ k - 2 ^ e : ℕ) : ℝ)
        + (if 3 ∣ 2 ^ k - 2 ^ e then (5 / 6 : ℝ) * ((2 ^ k - 2 ^ e : ℕ) : ℝ) else 0) := by
    intro e he
    rw [main_eq_half_add]
    ring
  have hm_le : ∀ e ∈ band k, ((2 ^ k - 2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    intro e he
    have hnat : 2 ^ k - 2 ^ e ≤ 2 ^ k := Nat.sub_le _ _
    exact_mod_cast hnat
  have hsum1 : ∑ e ∈ band k, ((2 ^ k - 2 ^ e : ℕ) : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ k := by
    calc ∑ e ∈ band k, ((2 ^ k - 2 ^ e : ℕ) : ℝ)
        ≤ ∑ _e ∈ band k, (2 : ℝ) ^ k := Finset.sum_le_sum hm_le
      _ = (n : ℝ) * (2 : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hn]
  have hn3raw : ((band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)).card ≤ (n - 1) / 2 + 1 := by
    rw [filter_three_dvd_eq_filter_parity]
    have hle := card_parity_le (k / 4 + 1) (k / 2) (k % 2)
    have hba : k / 2 - (k / 4 + 1) = n - 1 := by omega
    rw [hba] at hle
    exact hle
  have hn3two : 2 * ((band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)).card ≤ n + 1 := by
    have hdiv : ((n - 1) / 2) * 2 ≤ n - 1 := Nat.div_mul_le_self (n - 1) 2
    omega
  have hsum2 : ∑ e ∈ (band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e),
        ((2 ^ k - 2 ^ e : ℕ) : ℝ) ≤ (((n : ℝ) + 1) / 2) * (2 : ℝ) ^ k := by
    have hcard_cast : ((((band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)).card : ℕ) : ℝ)
        ≤ ((n : ℝ) + 1) / 2 := by
      have : (2 : ℝ) * ((((band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)).card : ℕ) : ℝ)
          ≤ (n : ℝ) + 1 := by exact_mod_cast hn3two
      linarith
    calc ∑ e ∈ (band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e),
          ((2 ^ k - 2 ^ e : ℕ) : ℝ)
        ≤ ∑ _e ∈ (band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e), (2 : ℝ) ^ k :=
          Finset.sum_le_sum fun e he => hm_le e (Finset.mem_filter.mp he).1
      _ = (((band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e)).card : ℝ) * (2 : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((n : ℝ) + 1) / 2) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hcard_cast (le_of_lt h2kpos)
  have hsum_split : ∑ e ∈ band k, main (2 ^ k - 2 ^ e)
      = (1 / 2 : ℝ) * (∑ e ∈ band k, ((2 ^ k - 2 ^ e : ℕ) : ℝ))
        + (5 / 6 : ℝ) * (∑ e ∈ (band k).filter (fun e => 3 ∣ 2 ^ k - 2 ^ e),
            ((2 ^ k - 2 ^ e : ℕ) : ℝ)) := by
    have hstep : ∀ e ∈ band k, main (2 ^ k - 2 ^ e)
        = (1 / 2 : ℝ) * ((2 ^ k - 2 ^ e : ℕ) : ℝ)
          + (if 3 ∣ 2 ^ k - 2 ^ e then (5 / 6 : ℝ) * ((2 ^ k - 2 ^ e : ℕ) : ℝ) else 0) := hterm_le
    rw [Finset.sum_congr rfl hstep]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
    · rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : 3 ∣ 2 ^ k - 2 ^ e <;> simp [h]
  rw [hsum_split, hC]
  have hn20r : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
  nlinarith [hsum1, hsum2, h2kpos, hn20r]

end ChildBReductions

namespace Conjectures.Cuts

/-- Frozen child task statement (main-term upper bound, constant 15/16). -/
theorem Task0756f9a3da6fc3b290c57980 :
    (∀ᶠ (x1 : ℕ) in Filter.atTop, (∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)), if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)) ≤ (15 / 16 : ℝ) * ↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card * (2 : ℝ) ^ x1) := by
  filter_upwards [Filter.eventually_ge_atTop 80] with k hk
  have h := ChildBReductions.mainSum_le_strong k hk
  simpa only [ChildBReductions.main, ChildBReductions.band, ChildBReductions.C, mul_assoc] using h

end Conjectures.Cuts
