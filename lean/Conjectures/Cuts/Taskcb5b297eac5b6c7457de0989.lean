import Mathlib

open scoped BigOperators

namespace Conjectures.Cuts.Taskcb5b297eac5b6c7457de0989Aux

private lemma three_dvd_even_two_pow_sub_one :
    ∀ d : ℕ, 3 ∣ 2 ^ (2 * d) - 1
  | 0 => by simp
  | d + 1 => by
      have ih : 3 ∣ 2 ^ (2 * d) - 1 := three_dvd_even_two_pow_sub_one d
      have hpos : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by decide)
      have heq : 2 ^ (2 * (d + 1)) - 1 = 3 * 2 ^ (2 * d) + (2 ^ (2 * d) - 1) := by
        have hpow : 2 ^ (2 * (d + 1)) = 4 * 2 ^ (2 * d) := by
          rw [show 2 * (d + 1) = 2 * d + 2 by ring, pow_add]
          ring
        omega
      rw [heq]
      exact dvd_add (dvd_mul_right 3 _) ih

private lemma three_dvd_two_pow_sub_of_even_diff {k e : ℕ} (d : ℕ) (hle : e ≤ k)
    (hd : k - e = 2 * d) : 3 ∣ 2 ^ k - 2 ^ e := by
  have hk : k = e + 2 * d := by omega
  have heq : 2 ^ k - 2 ^ e = 2 ^ e * (2 ^ (2 * d) - 1) := by
    rw [hk, pow_add, Nat.mul_sub_one]
  rw [heq]
  exact dvd_mul_of_dvd_right (three_dvd_even_two_pow_sub_one d) (2 ^ e)

private noncomputable def coeff (k e : ℕ) : ℝ :=
  if 3 ∣ 2 ^ k - 2 ^ e then (4 / 3 : ℝ) else (1 / 2 : ℝ)

private lemma coeff_ge_half (k e : ℕ) : (1 / 2 : ℝ) ≤ coeff k e := by
  unfold coeff
  split_ifs <;> norm_num

private lemma coeff_le_four_thirds (k e : ℕ) : coeff k e ≤ (4 / 3 : ℝ) := by
  unfold coeff
  split_ifs <;> norm_num

private lemma coeff_pair_ge {k m : ℕ} (hm : m + 1 ≤ k) :
    (11 / 6 : ℝ) ≤ coeff k m + coeff k (m + 1) := by
  rcases Nat.even_or_odd (k - m) with ⟨d, hd⟩ | ⟨d, hd⟩
  · have hdvd : 3 ∣ 2 ^ k - 2 ^ m :=
      three_dvd_two_pow_sub_of_even_diff d (by omega) (by omega)
    have h1 : coeff k m = (4 / 3 : ℝ) := by simp [coeff, hdvd]
    have h2 : (1 / 2 : ℝ) ≤ coeff k (m + 1) := coeff_ge_half k (m + 1)
    linarith
  · have hdvd : 3 ∣ 2 ^ k - 2 ^ (m + 1) :=
      three_dvd_two_pow_sub_of_even_diff d hm (by omega)
    have h1 : (1 / 2 : ℝ) ≤ coeff k m := coeff_ge_half k m
    have h2 : coeff k (m + 1) = (4 / 3 : ℝ) := by simp [coeff, hdvd]
    linarith

private lemma sum_coeff_range_ge (k : ℕ) :
    ∀ n a : ℕ, a + n ≤ k + 1 →
      (11 / 12 : ℝ) * (n : ℝ) - (5 / 12 : ℝ) ≤
        ∑ i ∈ Finset.range n, coeff k (a + i)
  | 0, _, _ => by norm_num
  | 1, a, _ => by
      simp only [Finset.range_one, Finset.sum_singleton, add_zero, Nat.cast_one]
      have h := coeff_ge_half k a
      linarith
  | n + 2, a, hle => by
      have ih := sum_coeff_range_ge k n a (by omega)
      have hpair : (11 / 6 : ℝ) ≤ coeff k (a + n) + coeff k (a + n + 1) :=
        coeff_pair_ge (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hidx : a + (n + 1) = a + n + 1 := by omega
      rw [hidx]
      push_cast
      linarith

end Conjectures.Cuts.Taskcb5b297eac5b6c7457de0989Aux

open Conjectures.Cuts.Taskcb5b297eac5b6c7457de0989Aux

theorem Conjectures.Cuts.Taskcb5b297eac5b6c7457de0989 :
    ∀ᶠ (x1 : ℕ) in Filter.atTop,
      ((11 / 12 : ℝ) - (1 / 300 : ℝ)) *
          ↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card * (2 : ℝ) ^ x1 ≤
        ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)),
          if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then
            (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ)
          else
            ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨2000, fun k hk => ?_⟩
  set a : ℕ := k / 4 + 1
  set b : ℕ := k / 2
  set I : Finset ℕ := Finset.Icc a b
  set L : ℕ := b + 1 - a
  have hbk : b ≤ k := by omega
  have hcard : I.card = L := by
    simp [I, L, Nat.card_Icc]
  have hL500 : 500 ≤ L := by omega
  have hLR : (500 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL500
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow_gap : (2048 : ℝ) * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ k := by
    calc
      (2048 : ℝ) * (2 : ℝ) ^ b = (2 : ℝ) ^ 11 * (2 : ℝ) ^ b := by norm_num
      _ = (2 : ℝ) ^ (11 + b) := (pow_add (2 : ℝ) 11 b).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hterm_ge : ∀ e ∈ I,
      coeff k e * (2 : ℝ) ^ k - (4 / 3 : ℝ) * (2 : ℝ) ^ b ≤
        (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ e then
          (4 : ℝ) * (((2 : ℕ) ^ k - (2 : ℕ) ^ e : ℕ) : ℝ) / (3 : ℝ)
        else
          (((2 : ℕ) ^ k - (2 : ℕ) ^ e : ℕ) : ℝ) / (2 : ℝ)) := by
    intro e he
    have heb : e ≤ b := (Finset.mem_Icc.mp he).2
    have hek : e ≤ k := heb.trans hbk
    have h2ek : (2 : ℕ) ^ e ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) hek
    have h2eb : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) heb
    have hcast : (((2 : ℕ) ^ k - (2 : ℕ) ^ e : ℕ) : ℝ) = (2 : ℝ) ^ k - (2 : ℝ) ^ e := by
      rw [Nat.cast_sub h2ek]
      push_cast
      rfl
    have hc_pos : 0 ≤ coeff k e := le_trans (by norm_num) (coeff_ge_half k e)
    have hc_le : coeff k e ≤ (4 / 3 : ℝ) := coeff_le_four_thirds k e
    have hrew :
        (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ e then
          (4 : ℝ) * (((2 : ℕ) ^ k - (2 : ℕ) ^ e : ℕ) : ℝ) / (3 : ℝ)
        else
          (((2 : ℕ) ^ k - (2 : ℕ) ^ e : ℕ) : ℝ) / (2 : ℝ)) =
          coeff k e * (((2 : ℕ) ^ k - (2 : ℕ) ^ e : ℕ) : ℝ) := by
      unfold coeff
      split_ifs <;> ring
    rw [hrew, hcast]
    have h1 : coeff k e * (2 : ℝ) ^ e ≤ coeff k e * (2 : ℝ) ^ b :=
      mul_le_mul_of_nonneg_left h2eb hc_pos
    have h2 : coeff k e * (2 : ℝ) ^ b ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ b :=
      mul_le_mul_of_nonneg_right hc_le (by positivity)
    linarith
  have hsum_coeff : (11 / 12 : ℝ) * (L : ℝ) - (5 / 12 : ℝ) ≤ ∑ e ∈ I, coeff k e := by
    have hIco : I = Finset.Ico a (b + 1) := (Finset.Ico_add_one_right_eq_Icc a b).symm
    rw [hIco, Finset.sum_Ico_eq_sum_range]
    exact sum_coeff_range_ge k L a (by omega)
  have hsum_lower :
      (∑ e ∈ I, coeff k e) * (2 : ℝ) ^ k - (4 / 3 : ℝ) * (L : ℝ) * (2 : ℝ) ^ b ≤
        ∑ e ∈ I,
          (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ e then
            (4 : ℝ) * (((2 : ℕ) ^ k - (2 : ℕ) ^ e : ℕ) : ℝ) / (3 : ℝ)
          else
            (((2 : ℕ) ^ k - (2 : ℕ) ^ e : ℕ) : ℝ) / (2 : ℝ)) := by
    calc
      (∑ e ∈ I, coeff k e) * (2 : ℝ) ^ k - (4 / 3 : ℝ) * (L : ℝ) * (2 : ℝ) ^ b
          = (∑ e ∈ I, coeff k e * (2 : ℝ) ^ k) -
              ∑ _e ∈ I, (4 / 3 : ℝ) * (2 : ℝ) ^ b := by
            rw [Finset.sum_mul, Finset.sum_const, hcard, nsmul_eq_mul]
            ring
      _ = ∑ e ∈ I, (coeff k e * (2 : ℝ) ^ k - (4 / 3 : ℝ) * (2 : ℝ) ^ b) := by
            rw [← Finset.sum_sub_distrib]
      _ ≤ _ := Finset.sum_le_sum hterm_ge
  have hmain1 :
      (11 / 12 : ℝ) * (L : ℝ) * (2 : ℝ) ^ k - (5 / 12 : ℝ) * (2 : ℝ) ^ k ≤
        (∑ e ∈ I, coeff k e) * (2 : ℝ) ^ k := by
    have hm := mul_le_mul_of_nonneg_right hsum_coeff h2pos.le
    linarith
  have hloss1 : (5 / 12 : ℝ) * (2 : ℝ) ^ k ≤ (1 / 1200 : ℝ) * (L : ℝ) * (2 : ℝ) ^ k := by
    have hL' : (5 / 12 : ℝ) ≤ (1 / 1200 : ℝ) * (L : ℝ) := by linarith
    calc
      (5 / 12 : ℝ) * (2 : ℝ) ^ k ≤ ((1 / 1200 : ℝ) * (L : ℝ)) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hL' h2pos.le
      _ = (1 / 1200 : ℝ) * (L : ℝ) * (2 : ℝ) ^ k := by ring
  have hloss2 :
      (4 / 3 : ℝ) * (L : ℝ) * (2 : ℝ) ^ b ≤ (1 / 1536 : ℝ) * (L : ℝ) * (2 : ℝ) ^ k := by
    have h0 : 0 ≤ (L : ℝ) := by positivity
    have hp := mul_le_mul_of_nonneg_left hpow_gap h0
    linarith
  have hpos_prod : 0 ≤ (L : ℝ) * (2 : ℝ) ^ k := mul_nonneg (by positivity) h2pos.le
  change ((11 / 12 : ℝ) - (1 / 300 : ℝ)) * (I.card : ℝ) * (2 : ℝ) ^ k ≤
    ∑ e ∈ I,
      if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ e then
        (4 : ℝ) * (((2 : ℕ) ^ k - (2 : ℕ) ^ e : ℕ) : ℝ) / (3 : ℝ)
      else
        (((2 : ℕ) ^ k - (2 : ℕ) ^ e : ℕ) : ℝ) / (2 : ℝ)
  rw [hcard]
  linarith
