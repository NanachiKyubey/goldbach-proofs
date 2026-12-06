import Goldbach.DoubleSieveProfileInner

/-! # Double sieve · A1: windows of the inner profile

* `Good4` of the inner integral (joint measurability and a bound on the box);
* window form of `inner y - inner (y-1)` and its size `≤ 765 / (T P4 log Z)`;
* the variation of the windows: `Σ_n |w_{n+1} - w_n| ≤ (1/T) · 1207 · 765 / (P4 log Z)`,
  from the monotone rank of the last factor (cell and thin bit) and the shift lemma. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

/-! ### Variation through a monotone rank -/

lemma step_le {q h : ℝ → ℝ} {r : ℝ → ℕ} {M H : ℝ} (hr : Monotone r)
    (hq : ∀ u v, r u = r v → q u = q v) (hqM : ∀ u, |q u| ≤ M) (hh : Antitone h)
    (hh0 : ∀ u, 0 ≤ h u) (hhH : ∀ u, h u ≤ H) {a b : ℝ} (hab : a ≤ b) :
    |q b * h b - q a * h a| ≤ 2 * M * H * ((r b : ℝ) - r a) + M * (h a - h b) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hqM 0)
  have hra : r a ≤ r b := hr hab
  have hhab : h b ≤ h a := hh hab
  have h1 : |q b - q a| ≤ 2 * M * ((r b : ℝ) - r a) := by
    rcases eq_or_lt_of_le hra with h | h
    · rw [hq a b h, sub_self, abs_zero, h, sub_self, mul_zero]
    · have : (1 : ℝ) ≤ (r b : ℝ) - r a := by
        have : r a + 1 ≤ r b := h
        have : ((r a : ℕ) : ℝ) + 1 ≤ r b := by exact_mod_cast this
        linarith
      calc |q b - q a| ≤ |q b| + |q a| := abs_sub _ _
        _ ≤ M + M := add_le_add (hqM b) (hqM a)
        _ = 2 * M * 1 := by ring
        _ ≤ _ := by gcongr
  have e : q b * h b - q a * h a = (q b - q a) * h b + q a * (h b - h a) := by ring
  rw [e]
  calc _ ≤ |(q b - q a) * h b| + |q a * (h b - h a)| := abs_add_le _ _
    _ = |q b - q a| * h b + |q a| * (h a - h b) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hh0 b), abs_of_nonpos (sub_nonpos.mpr hhab), neg_sub]
    _ ≤ (2 * M * ((r b : ℝ) - r a)) * H + M * (h a - h b) :=
        add_le_add (mul_le_mul h1 (hhH b) (hh0 b) ((abs_nonneg _).trans h1))
          (mul_le_mul_of_nonneg_right (hqM a) (sub_nonneg.mpr hhab))
    _ = _ := by ring

lemma bv_of_rank {q h : ℝ → ℝ} {r : ℝ → ℕ} {M H : ℝ} {R : ℕ} (hr : Monotone r)
    (hR : ∀ u, r u ≤ R) (hq : ∀ u v, r u = r v → q u = q v) (hqM : ∀ u, |q u| ≤ M)
    (hh : Antitone h) (hh0 : ∀ u, 0 ≤ h u) (hhH : ∀ u, h u ≤ H) (s : ℕ → ℝ) (hs : Monotone s)
    (N : ℕ) :
    ∑ n ∈ range N, |q (s (n + 1)) * h (s (n + 1)) - q (s n) * h (s n)| ≤
      (2 * M * R + M) * H := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hqM 0)
  have hH : 0 ≤ H := (hh0 0).trans (hhH 0)
  calc _ ≤ ∑ n ∈ range N, (2 * M * H * (((r (s (n + 1)) : ℝ)) - r (s n)) +
        M * (h (s n) - h (s (n + 1)))) :=
        sum_le_sum fun n _ => step_le hr hq hqM hh hh0 hhH (hs (Nat.le_succ n))
    _ = 2 * M * H * ((r (s N) : ℝ) - r (s 0)) + M * (h (s 0) - h (s N)) := by
        have htele : ∑ n ∈ range N, (h (s n) - h (s (n + 1))) = h (s 0) - h (s N) := by
          have := sum_range_sub (fun n => h (s n)) N
          rw [← neg_sub, ← this, ← sum_neg_distrib]
          exact sum_congr rfl fun n _ => by ring
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub (fun n => (r (s n) : ℝ)) N, htele]
    _ ≤ 2 * M * H * R + M * H := by
        have h1 : ((r (s N) : ℝ)) - r (s 0) ≤ R := by
          have : ((r (s N) : ℕ) : ℝ) ≤ R := by exact_mod_cast hR _
          have : (0 : ℝ) ≤ r (s 0) := Nat.cast_nonneg _
          linarith
        have h2 : h (s 0) - h (s N) ≤ H := by linarith [hhH (s 0), hh0 (s N)]
        gcongr
    _ = _ := by ring

/-! ### The shift lemma -/

lemma window_var_le {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) {V : ℝ}
    (hV : ∀ s ∈ Icc 0 δ, ∑ n ∈ range N, |g (s + (n + 1) * δ) - g (s + n * δ)| ≤ V) :
    ∑ n ∈ range N, |(∫ u in ((n : ℝ) + 1) * δ..((n : ℝ) + 2) * δ, g u) -
      ∫ u in (n : ℝ) * δ..((n : ℝ) + 1) * δ, g u| ≤ δ * V := by
  have hii : ∀ c : ℝ, IntervalIntegrable (fun s => g (s + c)) volume 0 δ := fun c =>
    ii_of_bdd (hg.comp (measurable_id.add_const c)) hδ.le fun s _ => hM _
  have hshift : ∀ c : ℝ, ∫ u in c..c + δ, g u = ∫ s in (0 : ℝ)..δ, g (s + c) := fun c => by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm]
  have hterm : ∀ n : ℕ, (∫ u in ((n : ℝ) + 1) * δ..((n : ℝ) + 2) * δ, g u) -
      ∫ u in (n : ℝ) * δ..((n : ℝ) + 1) * δ, g u =
      ∫ s in (0 : ℝ)..δ, (g (s + (n + 1) * δ) - g (s + n * δ)) := fun n => by
    rw [show ((n : ℝ) + 2) * δ = ((n : ℝ) + 1) * δ + δ by ring,
      show ((n : ℝ) + 1) * δ = (n : ℝ) * δ + δ by ring, hshift, hshift,
      ← intervalIntegral.integral_sub (hii _) (hii _)]
  have hmeas : ∀ n : ℕ, Measurable fun s => |g (s + (n + 1) * δ) - g (s + n * δ)| := fun n =>
    ((hg.comp (measurable_id.add_const _)).sub (hg.comp (measurable_id.add_const _))).abs
  have hii2 : ∀ n ∈ range N, IntervalIntegrable
      (fun s => |g (s + (n + 1) * δ) - g (s + n * δ)|) volume 0 δ := fun n _ =>
    ii_of_bdd (M := M + M) (hmeas n) hδ.le fun s _ => by
      rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hM _) (hM _))
  calc _ = ∑ n ∈ range N, |∫ s in (0 : ℝ)..δ, (g (s + (n + 1) * δ) - g (s + n * δ))| :=
        sum_congr rfl fun n _ => by rw [hterm]
    _ ≤ ∑ n ∈ range N, ∫ s in (0 : ℝ)..δ, |g (s + (n + 1) * δ) - g (s + n * δ)| :=
        sum_le_sum fun n _ => by
          have := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun s => g (s + (n + 1) * δ) - g (s + n * δ)) hδ.le
          simpa only [Real.norm_eq_abs] using this
    _ = ∫ s in (0 : ℝ)..δ, ∑ n ∈ range N, |g (s + (n + 1) * δ) - g (s + n * δ)| :=
        (intervalIntegral.integral_finsetSum hii2).symm
    _ ≤ ∫ s in (0 : ℝ)..δ, V := by
        refine intervalIntegral.integral_mono_on hδ.le ?_ intervalIntegrable_const hV
        refine ii_of_bdd (M := ∑ _n ∈ range N, (M + M))
          (Finset.measurable_sum _ fun n _ => hmeas n) hδ.le fun s _ => ?_
        rw [abs_of_nonneg (sum_nonneg fun n _ => abs_nonneg _)]
        exact sum_le_sum fun n _ => (abs_sub _ _).trans (add_le_add (hM _) (hM _))
    _ = δ * V := by simp

end DsA1

end

end Goldbach
