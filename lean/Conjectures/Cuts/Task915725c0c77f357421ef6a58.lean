import Mathlib

/-!
# `Conjectures.Cuts.Task915725c0c77f357421ef6a58`

Premise 1/2 of a cut of `L-goldbach-cut-588ec683a63e78fb23171be6` (route `minor-truncation`,
program `correlation`).

The target is the trivial truncation estimate: for every `x1 > 0` there is a threshold such that
for `x4` beyond it, for every subset `x6` of `Icc 1 (x4.sqrt.sqrt)` and every colouring `x8` and
every bounded weight `x9` (`|x9 n| ≤ 1`),

`|2 * ∑ n ∈ x6, n * (x13 n - x12 n) * (x9 n - x14 n)| ≤ x1 * x4`.

Route (the same reduction-by-size as the sibling cut proofs of this route): the sum only runs
over `n ≤ x4 ^ (1/4)`, so `∑ n ∈ x6, n ≤ x4 ^ (1/2)`.  The residual weight `x13 n - x12 n` is
`x12 n * (P n - 1)` with `P n = ∏_{7 ≤ p ≤ x11, p prime} p (p - [p | n ? 1 : 2]) / (p - 1) ^ 2`;
each factor is at most `p / (p - 1)`, and the product of `k / (k - 1)` over `Icc 2 y` telescopes
to `y`, so `|P n - 1| ≤ x11 = max 1 (log₂ x4 / 2)`.  The mean `x14 n` is an average of values of
`x9` over a nonempty class, hence `|x14 n| ≤ 1`.  Altogether the left-hand side is at most
`15 * x11 * x4 ^ (1/2) ≤ 135 * x4 ^ (3/4)`, which is `≤ x1 * x4` once `x1 * x4 ^ (1/4) ≥ 135`.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task915725c0c77f357421ef6a58_aux

/-! ### A telescoping product -/

lemma tel (y : ℕ) (hy : 1 ≤ y) :
    ∏ k ∈ Finset.Icc 2 y, ((k : ℝ) / ((k : ℝ) - 1)) = (y : ℝ) := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases h0 : y = 0
    · subst h0; simp
    · have hy1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr h0
      rw [Finset.prod_Icc_succ_top (by omega), ih hy1]
      have hcast : ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; ring
      rw [hcast, show (y : ℝ) + 1 - 1 = (y : ℝ) by ring]
      rw [mul_div_assoc']
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h0)

/-! ### The prime product -/

/-- Each local factor is at most `p / (p - 1)`. -/
lemma factor_le (p n : ℕ) (hp : 7 ≤ p) :
    ((p : ℝ) * ((p : ℝ) - if p ∣ n then (1 : ℝ) else 2)) / ((p : ℝ) - 1) ^ 2 ≤
      (p : ℝ) / ((p : ℝ) - 1) := by
  have h7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp1ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1
  have hnum : (p : ℝ) * ((p : ℝ) - if p ∣ n then (1 : ℝ) else 2) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    split_ifs <;> linarith
  calc ((p : ℝ) * ((p : ℝ) - if p ∣ n then (1 : ℝ) else 2)) / ((p : ℝ) - 1) ^ 2
      ≤ (p : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp

lemma factor_nonneg (p n : ℕ) (hp : 7 ≤ p) :
    (0 : ℝ) ≤ ((p : ℝ) * ((p : ℝ) - if p ∣ n then (1 : ℝ) else 2)) / ((p : ℝ) - 1) ^ 2 := by
  have h7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  apply div_nonneg _ (sq_nonneg _)
  apply mul_nonneg (by linarith)
  split_ifs <;> linarith

lemma prod_nonneg (y n : ℕ) :
    (0 : ℝ) ≤ ∏ p ∈ Finset.Icc 7 y with Nat.Prime p,
      ((p : ℝ) * ((p : ℝ) - if p ∣ n then (1 : ℝ) else 2)) / ((p : ℝ) - 1) ^ 2 := by
  refine Finset.prod_nonneg (fun p hp => ?_)
  exact factor_nonneg p n (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1

lemma prod_le (y n : ℕ) (hy : 1 ≤ y) :
    ∏ p ∈ Finset.Icc 7 y with Nat.Prime p,
        ((p : ℝ) * ((p : ℝ) - if p ∣ n then (1 : ℝ) else 2)) / ((p : ℝ) - 1) ^ 2 ≤ (y : ℝ) := by
  have h1 : ∏ p ∈ Finset.Icc 7 y with Nat.Prime p,
        ((p : ℝ) * ((p : ℝ) - if p ∣ n then (1 : ℝ) else 2)) / ((p : ℝ) - 1) ^ 2 ≤
      ∏ p ∈ Finset.Icc 7 y with Nat.Prime p, (p : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · exact factor_nonneg p n (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    · exact factor_le p n (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have h2 : ∏ p ∈ Finset.Icc 7 y with Nat.Prime p, (p : ℝ) / ((p : ℝ) - 1) ≤
      ∏ p ∈ Finset.Icc 7 y, (p : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
      (fun p hp => ?_) (fun p hp _ => ?_)
    · have h7 : (7 : ℝ) ≤ (p : ℝ) :=
        by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      exact div_nonneg (by linarith) (by linarith)
    · have h7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
      exact (le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mpr (by linarith)
  have h3 : ∏ p ∈ Finset.Icc 7 y, (p : ℝ) / ((p : ℝ) - 1) ≤
      ∏ k ∈ Finset.Icc 2 y, (k : ℝ) / ((k : ℝ) - 1) := by
    refine Finset.prod_le_prod_of_subset_of_one_le₀
      (Finset.Icc_subset_Icc (by omega) le_rfl) (fun k hk => ?_) (fun k hk _ => ?_)
    · have h7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact div_nonneg (by linarith) (by linarith)
    · have h2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact (le_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) - 1)).mpr (by linarith)
  exact h1.trans (h2.trans (h3.trans (le_of_eq (tel y hy))))

lemma abs_prod_sub_one_le (y n : ℕ) (hy : 1 ≤ y) :
    |(∏ p ∈ Finset.Icc 7 y with Nat.Prime p,
        ((p : ℝ) * ((p : ℝ) - if p ∣ n then (1 : ℝ) else 2)) / ((p : ℝ) - 1) ^ 2) - 1| ≤
      (y : ℝ) := by
  have h0 := prod_nonneg y n
  have h1 := prod_le y n hy
  have hy' : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  rw [abs_le]
  constructor <;> linarith

/-! ### The weight `x12` -/

lemma abs_x12 (n : ℕ) :
    |(if (2 : ℕ) ∣ n then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ n then (2 : ℝ) else (1 : ℝ)) *
        if (5 : ℕ) ∣ n then (4 : ℝ) else (3 : ℝ) else (0 : ℝ))| ≤ (15 / 4 : ℝ) := by
  split_ifs <;> norm_num [abs_of_nonneg]

/-! ### The class average -/

lemma abs_avg_le_one (x6 : Finset ℕ) (x8 : ℕ → ℕ) (x9 : ℕ → ℝ) (h9 : ∀ m, |x9 m| ≤ 1)
    (m : ℕ) (hm : m ∈ x6) :
    |(∑ k ∈ x6 with x8 k = x8 m, x9 k) / ((↑{k ∈ x6 | x8 k = x8 m}.card : ℝ))| ≤ 1 := by
  have hT : (x6.filter (fun k => x8 k = x8 m)).Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  have hcard : 0 < (x6.filter (fun k => x8 k = x8 m)).card := Finset.card_pos.mpr hT
  have hsum : |∑ k ∈ x6.filter (fun k => x8 k = x8 m), x9 k| ≤
      ((x6.filter (fun k => x8 k = x8 m)).card : ℝ) := by
    calc |∑ k ∈ x6.filter (fun k => x8 k = x8 m), x9 k|
        ≤ ∑ k ∈ x6.filter (fun k => x8 k = x8 m), |x9 k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ x6.filter (fun k => x8 k = x8 m), (1 : ℝ) :=
          Finset.sum_le_sum (fun k _ => h9 k)
      _ = ((x6.filter (fun k => x8 k = x8 m)).card : ℝ) := by simp
  have hpos : (0 : ℝ) < ((x6.filter (fun k => x8 k = x8 m)).card : ℝ) := by exact_mod_cast hcard
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact hsum

/-! ### Sums over a subset of `Icc 1 N` -/

lemma sum_le_sq (x6 : Finset ℕ) (N : ℕ) (hx6 : x6 ⊆ Finset.Icc 1 N) (hN : 1 ≤ N) :
    ∑ n ∈ x6, (n : ℝ) ≤ (N : ℝ) ^ 2 := by
  have h1 : ∑ n ∈ x6, (n : ℝ) ≤ ∑ _n ∈ x6, (N : ℝ) := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    have : n ≤ N := (Finset.mem_Icc.mp (hx6 hn)).2
    exact_mod_cast this
  have hcard : x6.card ≤ N := by
    calc x6.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hx6
      _ = N := by simp
  have h2 : (x6.card : ℝ) * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
    have : (x6.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right this (by positivity)
  calc ∑ n ∈ x6, (n : ℝ) ≤ ∑ _n ∈ x6, (N : ℝ) := h1
    _ = (x6.card : ℝ) * (N : ℝ) := by simp
    _ ≤ (N : ℝ) * (N : ℝ) := h2
    _ = (N : ℝ) ^ 2 := by ring

/-! ### Real powers -/

lemma le_rpow_half {u t : ℝ} (hu : 0 ≤ u) (h : u ^ (2 : ℕ) ≤ t) : u ≤ t ^ (1 / 2 : ℝ) := by
  have hstep := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hu, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    Real.rpow_one] at hstep

lemma le_rpow_quarter {u t : ℝ} (hu : 0 ≤ u) (h : u ^ (4 : ℕ) ≤ t) : u ≤ t ^ (1 / 4 : ℝ) := by
  have hstep := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hu, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
    Real.rpow_one] at hstep

lemma log_le_four_rpow_quarter (t : ℝ) (ht : 1 ≤ t) : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have htpos : 0 < t := by linarith
  have hq : (t ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hlog : Real.log t = 4 * Real.log (t ^ (1 / 4 : ℝ)) := by
    conv_lhs => rw [← hq]
    rw [Real.log_pow]
    push_cast
    ring
  have hqpos : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos htpos _
  rw [hlog]
  linarith [Real.log_le_sub_one_of_pos hqpos]

lemma nat_log_le (x4 : ℕ) (hx4 : 2 ≤ x4) :
    ((Nat.log 2 x4 : ℕ) : ℝ) ≤ Real.log (x4 : ℝ) / Real.log 2 := by
  have hpow : 2 ^ Nat.log 2 x4 ≤ x4 := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 x4) ≤ (x4 : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 x4) ≤ Real.log (x4 : ℝ) :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  linarith

end Conjectures.Cuts.Task915725c0c77f357421ef6a58_aux

open Conjectures.Cuts.Task915725c0c77f357421ef6a58_aux

theorem Conjectures.Cuts.Task915725c0c77f357421ef6a58 :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         ∀ x6 ⊆ Finset.Icc (1 : ℕ) x4.sqrt.sqrt,           ∀ (x8 : ℕ → ℕ) (x9 : ℕ → ℝ),             (∀ (x10 : ℕ), |x9 x10| ≤ (1 : ℝ)) →               have x11 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x4 / (2 : ℕ));               have x12 : ℕ → ℝ := fun (x12 : ℕ) => if (2 : ℕ) ∣ x12 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x12 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x12 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ);               have x13 : ℕ → ℝ := fun (x13 : ℕ) => x12 x13 * ∏ x14 ∈ Finset.Icc (7 : ℕ) x11 with Nat.Prime x14, (↑x14 : ℝ) * ((↑x14 : ℝ) - if x14 ∣ x13 then (1 : ℝ) else (2 : ℝ)) / ((↑x14 : ℝ) - (1 : ℝ)) ^ (2 : ℕ);               have x14 : ℕ → ℝ := fun (x14 : ℕ) => (∑ x15 ∈ x6 with x8 x15 = x8 x14, x9 x15) / (↑{x15 ∈ x6 | x8 x15 = x8 x14}.card : ℝ);               |(2 : ℝ) * ∑ x15 ∈ x6, (↑x15 : ℝ) * (x13 x15 - x12 x15) * (x9 x15 - x14 x15)| ≤ x1 * (↑x4 : ℝ) := by
  intro x1 hx1
  refine ⟨max 2 (Nat.ceil ((135 / x1) ^ 4) + 1), ?_⟩
  intro x4 hx4 x6 hx6 x8 x9 hx9 x11 x12 x13 x14
  have hx4two : 2 ≤ x4 := le_trans (Nat.le_max_left _ _) hx4
  have hx4one : 1 ≤ x4 := by omega
  set t : ℝ := (x4 : ℝ) with htdef
  have ht1 : (1 : ℝ) ≤ t := by rw [htdef]; exact_mod_cast hx4one
  have ht0 : (0 : ℝ) ≤ t := by rw [htdef]; linarith
  have htpos : (0 : ℝ) < t := by linarith
  -- the bound on the length of the summation range
  have hsq1 : (x4.sqrt.sqrt) ^ 2 ≤ x4.sqrt := Nat.le_sqrt'.mp le_rfl
  have hsq2 : (x4.sqrt) ^ 2 ≤ x4 := Nat.le_sqrt'.mp le_rfl
  have hNhalf : ((x4.sqrt.sqrt : ℕ) : ℝ) ^ 2 ≤ t ^ (1 / 2 : ℝ) := by
    have ha : ((x4.sqrt.sqrt : ℕ) : ℝ) ^ 2 ≤ ((x4.sqrt : ℕ) : ℝ) := by exact_mod_cast hsq1
    have hb : ((x4.sqrt : ℕ) : ℝ) ^ 2 ≤ t := by
      rw [htdef]; exact_mod_cast hsq2
    have hc : (((x4.sqrt.sqrt : ℕ) : ℝ) ^ 2) ^ (2 : ℕ) ≤ ((x4.sqrt : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ha 2
    exact le_rpow_half (by positivity) (hc.trans hb)
  -- the size of `x11`
  have hx11 : (x11 : ℝ) ≤ 1 + ((Nat.log 2 x4 : ℕ) : ℝ) := by
    have : x11 ≤ 1 + Nat.log 2 x4 := by
      refine max_le (by omega) (by omega)
    exact_mod_cast this
  have hlog : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter t ht1
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hquarter1 : (1 : ℝ) ≤ t ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow (by norm_num) ht1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [Real.one_rpow] at this
  have hx11' : (x11 : ℝ) ≤ 9 * t ^ (1 / 4 : ℝ) := by
    have h1 : (x11 : ℝ) ≤ 1 + Real.log t / Real.log 2 :=
      le_trans hx11 (by gcongr; exact nat_log_le x4 hx4two)
    have h2 : Real.log t / Real.log 2 ≤ 8 * t ^ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      have hq0 : (0 : ℝ) ≤ t ^ (1 / 4 : ℝ) := by positivity
      have hmul : t ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ≤ t ^ (1 / 4 : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl2 hq0
      linarith
    linarith
  -- the threshold
  have hthr : (135 / x1) ^ 4 ≤ t := by
    have hceil : (135 / x1) ^ 4 ≤ (Nat.ceil ((135 / x1) ^ 4) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil ((135 / x1) ^ 4) ≤ x4 := by
      have := le_trans (Nat.le_max_right 2 _) hx4
      omega
    have : (Nat.ceil ((135 / x1) ^ 4) : ℝ) ≤ t := by rw [htdef]; exact_mod_cast hle
    linarith
  have h135 : (135 : ℝ) ≤ x1 * t ^ (1 / 4 : ℝ) := by
    have ha : 0 ≤ 135 / x1 := by positivity
    have hb : 135 / x1 ≤ t ^ (1 / 4 : ℝ) := le_rpow_quarter ha hthr
    have : x1 * (135 / x1) ≤ x1 * t ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hb hx1.le
    have hx : x1 * (135 / x1) = 135 := by field_simp [ne_of_gt hx1]
    linarith
  -- the summands
  have hterm : ∀ n ∈ x6, |(n : ℝ) * (x13 n - x12 n) * (x9 n - x14 n)| ≤
      (n : ℝ) * ((15 / 4 : ℝ) * (x11 : ℝ)) * 2 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hx6 hn)).1
    have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have ha : |x13 n - x12 n| ≤ (15 / 4 : ℝ) * (x11 : ℝ) := by
      have h12 : |x12 n| ≤ (15 / 4 : ℝ) := abs_x12 n
      have hP := abs_prod_sub_one_le x11 n (Nat.le_max_left 1 _)
      have heq : x13 n - x12 n = x12 n *
          ((∏ p ∈ Finset.Icc 7 x11 with Nat.Prime p,
            ((p : ℝ) * ((p : ℝ) - if p ∣ n then (1 : ℝ) else 2)) / ((p : ℝ) - 1) ^ 2) - 1) := by
        dsimp [x13]; ring
      rw [heq, abs_mul]
      exact mul_le_mul h12 hP (abs_nonneg _) (by norm_num)
    have hb : |x9 n - x14 n| ≤ 2 := by
      have h1 : |x9 n| ≤ 1 := hx9 n
      have h2 : |x14 n| ≤ 1 := abs_avg_le_one x6 x8 x9 hx9 n hn
      have h1' := abs_le.mp h1
      have h2' := abs_le.mp h2
      rw [abs_le]
      constructor <;> linarith
    have habs : |(n : ℝ) * (x13 n - x12 n) * (x9 n - x14 n)| =
        (n : ℝ) * |x13 n - x12 n| * |x9 n - x14 n| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hnn]
    rw [habs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha hnn) hb (abs_nonneg _) (by positivity)
  -- the sum
  have hsum : |(2 : ℝ) * ∑ n ∈ x6, (n : ℝ) * (x13 n - x12 n) * (x9 n - x14 n)| ≤
      15 * (x11 : ℝ) * ((x4.sqrt.sqrt : ℕ) : ℝ) ^ 2 := by
    have hA : |(2 : ℝ) * ∑ n ∈ x6, (n : ℝ) * (x13 n - x12 n) * (x9 n - x14 n)| ≤
        2 * ∑ n ∈ x6, |(n : ℝ) * (x13 n - x12 n) * (x9 n - x14 n)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    have hB : ∑ n ∈ x6, |(n : ℝ) * (x13 n - x12 n) * (x9 n - x14 n)| ≤
        ∑ n ∈ x6, ((n : ℝ) * ((15 / 4 : ℝ) * (x11 : ℝ)) * 2) := Finset.sum_le_sum hterm
    have hC : ∑ n ∈ x6, ((n : ℝ) * ((15 / 4 : ℝ) * (x11 : ℝ)) * 2) =
        ((15 / 4 : ℝ) * (x11 : ℝ) * 2) * ∑ n ∈ x6, (n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      ring
    have hD : ∑ n ∈ x6, (n : ℝ) ≤ ((x4.sqrt.sqrt : ℕ) : ℝ) ^ 2 :=
      sum_le_sq x6 x4.sqrt.sqrt hx6 (by
        have : 1 ≤ x4.sqrt := Nat.le_sqrt'.mpr (by omega)
        have : 1 ≤ x4.sqrt.sqrt := Nat.le_sqrt'.mpr (by
          have : 1 * 1 ≤ x4.sqrt := by omega
          omega)
        exact this)
    have hE : (2 : ℝ) * ∑ n ∈ x6, |(n : ℝ) * (x13 n - x12 n) * (x9 n - x14 n)| ≤
        2 * (((15 / 4 : ℝ) * (x11 : ℝ) * 2) * ((x4.sqrt.sqrt : ℕ) : ℝ) ^ 2) := by
      have : ∑ n ∈ x6, |(n : ℝ) * (x13 n - x12 n) * (x9 n - x14 n)| ≤
          ((15 / 4 : ℝ) * (x11 : ℝ) * 2) * ((x4.sqrt.sqrt : ℕ) : ℝ) ^ 2 :=
        calc ∑ n ∈ x6, |(n : ℝ) * (x13 n - x12 n) * (x9 n - x14 n)|
            ≤ ∑ n ∈ x6, ((n : ℝ) * ((15 / 4 : ℝ) * (x11 : ℝ)) * 2) := hB
          _ = ((15 / 4 : ℝ) * (x11 : ℝ) * 2) * ∑ n ∈ x6, (n : ℝ) := hC
          _ ≤ ((15 / 4 : ℝ) * (x11 : ℝ) * 2) * ((x4.sqrt.sqrt : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hD (by positivity)
      linarith
    linarith [hA.trans hE]
  -- the final numeric estimate
  have h34 : t ^ (3 / 4 : ℝ) = t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add htpos]
    norm_num
  have h14 : t = t ^ (3 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add htpos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  calc |(2 : ℝ) * ∑ n ∈ x6, (n : ℝ) * (x13 n - x12 n) * (x9 n - x14 n)|
      ≤ 15 * (x11 : ℝ) * ((x4.sqrt.sqrt : ℕ) : ℝ) ^ 2 := hsum
    _ ≤ 15 * (9 * t ^ (1 / 4 : ℝ)) * t ^ (1 / 2 : ℝ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hx11' (by norm_num)) hNhalf
          (by positivity) (by positivity)
    _ = 135 * t ^ (3 / 4 : ℝ) := by rw [h34]; ring
    _ ≤ (x1 * t ^ (1 / 4 : ℝ)) * t ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h135 (by positivity)
    _ = x1 * (t ^ (3 / 4 : ℝ) * t ^ (1 / 4 : ℝ)) := by ring
    _ = x1 * t := by rw [← h14]
