import Goldbach.Defs

/-!
# Goldbach.ModelMajorAux2: exponential sums over multiples of `d` on a major arc

Mathlib-only analytic toolkit for `Goldbach.ModelMajor`.  With `α = a/q + β`:

* `norm_major_not_dvd`: for `q ∤ d`, `d ≤ Q0`, `|β| ≤ 1/(2 q Q0)`,
  `|∑_{k ≤ K} e(d k α)| ≤ q/r + q/(q - r)` with `r = d a mod q`;
* `norm_major_dvd`: for `q ∣ d`, `|d β| ≤ 1/2`,
  `|w ∑_{k ≤ N/d} e(d k α) - (w/d) ∑_{m ≤ N} e(m β)| ≤ |w| (π + 1)`,
  uniformly in `N` and `β` (exact block identity, no factor `1 + N|β|`).
-/

namespace Goldbach

namespace ModelMajor

open Finset

/-! ## Basic properties of `e` -/

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_eq_exp_I_mul (x : ℝ) :
    e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold e
  congr 1
  push_cast
  ring

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq_exp_I_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem e_natCast (n : ℕ) : e (n : ℝ) = 1 := by
  have h : e (n : ℝ) = Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) := by
    unfold e
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

theorem e_natCast_add (n : ℕ) (y : ℝ) : e ((n : ℝ) + y) = e y := by
  rw [e_add, e_natCast, one_mul]

theorem e_nat_mul (k : ℕ) (x : ℝ) : e ((k : ℝ) * x) = e x ^ k := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have e2 : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [e_eq_exp_I_mul, Complex.norm_exp_I_mul_ofReal_sub_one, e2, Real.norm_eq_abs, abs_mul,
    abs_two]

theorem norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [norm_e_sub_one]
  have h : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

/-! ## Geometric sums -/

theorem geom_Icc_mul (z : ℂ) (K : ℕ) :
    (∑ k ∈ Icc 1 K, z ^ k) * (z - 1) = z ^ (K + 1) - z := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ K + 1), add_mul, ih]
    ring

theorem norm_geom_mul_le (z : ℂ) (hz : ‖z‖ = 1) (K : ℕ) :
    ‖∑ k ∈ Icc 1 K, z ^ k‖ * ‖z - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_Icc_mul]
  calc ‖z ^ (K + 1) - z‖ ≤ ‖z ^ (K + 1)‖ + ‖z‖ := norm_sub_le _ _
    _ = 2 := by
        rw [norm_pow, hz, one_pow]
        norm_num

/-! ## Jordan's inequality in the forms needed -/

theorem two_mul_le_sin_pi (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    2 * y ≤ Real.sin (Real.pi * y) := by
  have hpi := Real.pi_pos
  have h := Real.mul_le_sin (x := Real.pi * y) (mul_nonneg hpi.le hy0)
    (by have := mul_le_mul_of_nonneg_left hy1 hpi.le; linarith)
  have e1 : 2 / Real.pi * (Real.pi * y) = 2 * y := by
    rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [e1] at h
  exact h

/-- `2x(1-x) ≤ sin(πx)` on `[0,1]`. -/
theorem two_mul_mul_le_sin_pi (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    2 * x * (1 - x) ≤ Real.sin (Real.pi * x) := by
  rcases le_total x (1 / 2) with h | h
  · have hj := two_mul_le_sin_pi x h0 h
    nlinarith [mul_nonneg h0 h0]
  · have hj := two_mul_le_sin_pi (1 - x) (by linarith) (by linarith)
    have e2 : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [e2] at hj
    nlinarith [sq_nonneg (1 - x)]

/-- `2|x| ≤ |sin(πx)|` for `|x| ≤ 1/2`. -/
theorem two_abs_le_abs_sin_pi (x : ℝ) (hx : |x| ≤ 1 / 2) :
    2 * |x| ≤ |Real.sin (Real.pi * x)| := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact (two_mul_le_sin_pi x h h2).trans (le_abs_self _)
  · rw [abs_of_nonpos h]
    have h3 := two_mul_le_sin_pi (-x) (by linarith) (by linarith)
    have e2 : Real.sin (Real.pi * -x) = -Real.sin (Real.pi * x) := by
      rw [mul_neg, Real.sin_neg]
    rw [e2] at h3
    exact h3.trans (neg_le_abs _)

/-- For `0 < x < 1`: `|∑_{k ≤ K} e(x)^k| ≤ 1/(2x) + 1/(2(1-x))`. -/
theorem norm_geom_e_le (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (K : ℕ) :
    ‖∑ k ∈ Icc 1 K, e x ^ k‖ ≤ 1 / (2 * x) + 1 / (2 * (1 - x)) := by
  have hS := norm_geom_mul_le (e x) (norm_e x) K
  rw [norm_e_sub_one] at hS
  have hJ := two_mul_mul_le_sin_pi x h0.le h1.le
  have h1x : 0 < 1 - x := by linarith
  have hpos : 0 < x * (1 - x) := mul_pos h0 h1x
  have habs : 2 * x * (1 - x) ≤ |Real.sin (Real.pi * x)| := hJ.trans (le_abs_self _)
  have hS0 : 0 ≤ ‖∑ k ∈ Icc 1 K, e x ^ k‖ := norm_nonneg _
  have key : ‖∑ k ∈ Icc 1 K, e x ^ k‖ * (4 * (x * (1 - x))) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left habs hS0]
  have hx : x ≠ 0 := h0.ne'
  have hx1 : 1 - x ≠ 0 := h1x.ne'
  have e3 : 1 / (2 * x) + 1 / (2 * (1 - x)) = 2 / (4 * (x * (1 - x))) := by
    field
  have h4 : (0 : ℝ) < 4 * (x * (1 - x)) := mul_pos (by norm_num) hpos
  rw [e3, le_div_iff₀ h4]
  exact key

/-- The geometric sum at `x = R/Q + t`, `1 ≤ R ≤ Q - 1`, `|t| ≤ 1/(2Q)`. -/
theorem norm_geom_e_le_res (Qr R t : ℝ) (hQ : 0 < Qr) (hR1 : 1 ≤ R) (hR2 : R ≤ Qr - 1)
    (ht : |t| ≤ 1 / (2 * Qr)) (K : ℕ) :
    ‖∑ k ∈ Icc 1 K, e (R / Qr + t) ^ k‖ ≤ Qr / R + Qr / (Qr - R) := by
  have hR0 : 0 < R := by linarith
  have hQR : 0 < Qr - R := by linarith
  have hv : 1 / (2 * Qr) = 1 / Qr / 2 := by ring
  rw [hv] at ht
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  have hinv : 0 < 1 / Qr := one_div_pos.mpr hQ
  have hu : 1 / Qr ≤ R / Qr := div_le_div_of_nonneg_right hR1 hQ.le
  have hu' : 1 / Qr ≤ (Qr - R) / Qr := div_le_div_of_nonneg_right (by linarith) hQ.le
  have he : (Qr - R) / Qr = 1 - R / Qr := by rw [sub_div, div_self hQ.ne']
  have hupos : 0 < R / Qr := div_pos hR0 hQ
  have hu'pos : 0 < (Qr - R) / Qr := div_pos hQR hQ
  have hx0 : 0 < R / Qr + t := by linarith
  have hx1 : R / Qr + t < 1 := by linarith
  have h2x : R / Qr ≤ 2 * (R / Qr + t) := by linarith
  have h2x' : (Qr - R) / Qr ≤ 2 * (1 - (R / Qr + t)) := by linarith
  have hgeom := norm_geom_e_le (R / Qr + t) hx0 hx1 K
  have b1 : 1 / (2 * (R / Qr + t)) ≤ Qr / R := by
    have h := one_div_le_one_div_of_le hupos h2x
    rwa [one_div_div] at h
  have b2 : 1 / (2 * (1 - (R / Qr + t))) ≤ Qr / (Qr - R) := by
    have h := one_div_le_one_div_of_le hu'pos h2x'
    rwa [one_div_div] at h
  linarith

/-! ## The phase `e(d k α)` at `α = a/q + β` -/

/-- With `r = d a mod q`: `e(d k (a/q + β)) = e(r/q + d β)^k`. -/
theorem e_mul_major (d k a q : ℕ) (hq : 0 < q) (β : ℝ) :
    e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β)) =
      e (((d * a % q : ℕ) : ℝ) / q + (d : ℝ) * β) ^ k := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv : ((d * a : ℕ) : ℝ) =
      (q : ℝ) * ((d * a / q : ℕ) : ℝ) + ((d * a % q : ℕ) : ℝ) := by
    have h := Nat.div_add_mod (d * a) q
    exact_mod_cast h.symm
  have h1 : (d : ℝ) * (a : ℝ) / q =
      ((d * a / q : ℕ) : ℝ) + ((d * a % q : ℕ) : ℝ) / q := by
    rw [← Nat.cast_mul d a, hdiv, add_div, mul_div_cancel_left₀ _ hq']
  have h2 : ((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β) =
      ((k * (d * a / q) : ℕ) : ℝ) +
        (k : ℝ) * (((d * a % q : ℕ) : ℝ) / q + (d : ℝ) * β) := by
    have e1 : ((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β) =
        (k : ℝ) * ((d : ℝ) * (a : ℝ) / q) + (k : ℝ) * ((d : ℝ) * β) := by
      push_cast
      ring
    rw [e1, h1]
    push_cast
    ring
  rw [h2, e_natCast_add, e_nat_mul]

/-- `q ∤ d`: the geometric sum over the multiples of `d` on the arc around `a/q`. -/
theorem norm_major_not_dvd (Q0 q a d K : ℕ) (β : ℝ) (hq : 0 < q) (hcop : Nat.Coprime a q)
    (hd1 : 1 ≤ d) (hdQ : d ≤ Q0) (hqd : ¬ q ∣ d) (hβ : |β| ≤ 1 / (2 * (q : ℝ) * Q0)) :
    ‖∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β))‖ ≤
      (q : ℝ) / ((d * a % q : ℕ) : ℝ) + (q : ℝ) / ((q : ℝ) - ((d * a % q : ℕ) : ℝ)) := by
  have hrq : d * a % q < q := Nat.mod_lt _ hq
  have hr0 : 0 < d * a % q := by
    rcases Nat.eq_zero_or_pos (d * a % q) with h | h
    · exact absurd ((Nat.Coprime.symm hcop).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)) hqd
    · exact h
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hQ0pos : (0 : ℝ) < (Q0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ0' : (Q0 : ℝ) ≠ 0 := hQ0pos.ne'
  have hR1 : (1 : ℝ) ≤ ((d * a % q : ℕ) : ℝ) := Nat.one_le_cast.mpr hr0
  have hR2 : ((d * a % q : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
    have h : ((d * a % q + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hrq)
    push_cast at h
    linarith
  have ht : |(d : ℝ) * β| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
    calc (d : ℝ) * |β| ≤ (Q0 : ℝ) * (1 / (2 * (q : ℝ) * Q0)) :=
          mul_le_mul (Nat.cast_le.mpr hdQ) hβ (abs_nonneg β) hQ0pos.le
      _ = 1 / (2 * (q : ℝ)) := by
          rw [mul_one_div, mul_comm (2 * (q : ℝ)) (Q0 : ℝ), ← div_div, div_self hQ0']
  have hsum : ∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β)) =
      ∑ k ∈ Icc 1 K, e (((d * a % q : ℕ) : ℝ) / q + (d : ℝ) * β) ^ k :=
    sum_congr rfl (fun k _ => e_mul_major d k a q hq β)
  rw [hsum]
  exact norm_geom_e_le_res (q : ℝ) _ _ hqpos hR1 hR2 ht K

/-! ## Blocks of length `d`: exact identity -/

/-- Splitting off the last `t` terms of a sum over `[1, n + t]`. -/
theorem sum_Icc_add {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n t : ℕ) :
    ∑ m ∈ Icc 1 (n + t), g m = ∑ m ∈ Icc 1 n, g m + ∑ j ∈ range t, g (n + j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, sum_Icc_succ_top (by omega : 1 ≤ n + t + 1), ih, sum_range_succ, add_assoc]

/-- `G(d, β) = ∑_{j < d} e((j + 1 - d) β)`. -/
noncomputable def blockFactor (d : ℕ) (β : ℝ) : ℂ :=
  ∑ j ∈ range d, e (((j : ℝ) + 1 - (d : ℝ)) * β)

/-- `∑_{m ≤ dK} e(mβ) = G(d, β) ∑_{k ≤ K} e(dkβ)`. -/
theorem sum_Icc_mul_eq (d : ℕ) (β : ℝ) (K : ℕ) :
    ∑ m ∈ Icc 1 (d * K), e ((m : ℝ) * β) =
      blockFactor d β * ∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e1 : d * (K + 1) = d * K + d := by ring
    have hblock : ∑ j ∈ range d, e (((d * K + j + 1 : ℕ) : ℝ) * β) =
        blockFactor d β * e (((d * (K + 1) : ℕ) : ℝ) * β) := by
      unfold blockFactor
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      rw [← e_add]
      congr 1
      push_cast
      ring
    calc ∑ m ∈ Icc 1 (d * (K + 1)), e ((m : ℝ) * β)
        = ∑ m ∈ Icc 1 (d * K + d), e ((m : ℝ) * β) := by rw [e1]
      _ = ∑ m ∈ Icc 1 (d * K), e ((m : ℝ) * β) +
            ∑ j ∈ range d, e (((d * K + j + 1 : ℕ) : ℝ) * β) :=
          sum_Icc_add (fun m : ℕ => e ((m : ℝ) * β)) (d * K) d
      _ = blockFactor d β * ∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β) +
            blockFactor d β * e (((d * (K + 1) : ℕ) : ℝ) * β) := by rw [ih, hblock]
      _ = blockFactor d β * ∑ k ∈ Icc 1 (K + 1), e (((d * k : ℕ) : ℝ) * β) := by
          rw [sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
          ring

/-- `|d - G(d, β)| ≤ 2π d² |β|`. -/
theorem norm_sub_blockFactor_le (d : ℕ) (β : ℝ) :
    ‖(d : ℂ) - blockFactor d β‖ ≤ (d : ℝ) * (2 * Real.pi * ((d : ℝ) * |β|)) := by
  unfold blockFactor
  have e2 : (d : ℂ) = ∑ _j ∈ range d, (1 : ℂ) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [e2, ← sum_sub_distrib]
  calc ‖∑ j ∈ range d, ((1 : ℂ) - e (((j : ℝ) + 1 - (d : ℝ)) * β))‖
      ≤ ∑ j ∈ range d, ‖(1 : ℂ) - e (((j : ℝ) + 1 - (d : ℝ)) * β)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range d, 2 * Real.pi * ((d : ℝ) * |β|) := by
        apply sum_le_sum
        intro j hj
        have hj' : j < d := mem_range.mp hj
        rw [norm_sub_rev]
        refine (norm_e_sub_one_le _).trans ?_
        have h1 : |((j : ℝ) + 1 - (d : ℝ)) * β| ≤ (d : ℝ) * |β| := by
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg β)
          have hjd : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hj'
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          rw [abs_le]
          constructor <;> linarith
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (d : ℝ) * (2 * Real.pi * ((d : ℝ) * |β|)) := by
        rw [sum_const, card_range, nsmul_eq_mul]

/-- Complete blocks: `|d ∑_{k ≤ K} e(dkβ) - ∑_{m ≤ dK} e(mβ)| ≤ π d` when `|dβ| ≤ 1/2`,
uniformly in `K` and `β`. -/
theorem block_compare_sharp (d : ℕ) (β : ℝ) (hdβ : |(d : ℝ) * β| ≤ 1 / 2) (K : ℕ) :
    ‖(d : ℂ) * ∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β) -
        ∑ m ∈ Icc 1 (d * K), e ((m : ℝ) * β)‖ ≤ Real.pi * (d : ℝ) := by
  rw [sum_Icc_mul_eq, ← sub_mul, norm_mul]
  have hG := norm_sub_blockFactor_le d β
  have hT : ‖∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β)‖ * ((d : ℝ) * |β|) ≤ 1 / 2 := by
    have hpow : ∀ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β) = e ((d : ℝ) * β) ^ k := by
      intro k _
      rw [← e_nat_mul]
      congr 1
      push_cast
      ring
    rw [sum_congr rfl hpow]
    have h1 := norm_geom_mul_le (e ((d : ℝ) * β)) (norm_e _) K
    rw [norm_e_sub_one] at h1
    have h2 := two_abs_le_abs_sin_pi ((d : ℝ) * β) hdβ
    have h3 : |(d : ℝ) * β| = (d : ℝ) * |β| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
    rw [h3] at h2
    have hn := norm_nonneg (∑ k ∈ Icc 1 K, e ((d : ℝ) * β) ^ k)
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]
  have hT0 := norm_nonneg (∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β))
  have hpi := Real.pi_pos
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  calc ‖(d : ℂ) - blockFactor d β‖ * ‖∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β)‖
      ≤ ((d : ℝ) * (2 * Real.pi * ((d : ℝ) * |β|))) *
          ‖∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β)‖ :=
        mul_le_mul_of_nonneg_right hG hT0
    _ = 2 * Real.pi * (d : ℝ) *
          (‖∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β)‖ * ((d : ℝ) * |β|)) := by ring
    _ ≤ 2 * Real.pi * (d : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = Real.pi * (d : ℝ) := by ring

/-- All of `[1, N]`: `|d ∑_{k ≤ N/d} e(dkβ) - ∑_{m ≤ N} e(mβ)| ≤ (π + 1) d` when
`|dβ| ≤ 1/2`, uniformly in `N` and `β`. -/
theorem block_compare_sharp_full (d : ℕ) (hd : 0 < d) (β : ℝ) (hdβ : |(d : ℝ) * β| ≤ 1 / 2)
    (N : ℕ) :
    ‖(d : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
        ∑ m ∈ Icc 1 N, e ((m : ℝ) * β)‖ ≤ (Real.pi + 1) * (d : ℝ) := by
  have h1 := block_compare_sharp d β hdβ (N / d)
  have hN : d * (N / d) + N % d = N := Nat.div_add_mod N d
  have h2 : ∑ m ∈ Icc 1 N, e ((m : ℝ) * β) =
      ∑ m ∈ Icc 1 (d * (N / d)), e ((m : ℝ) * β) +
        ∑ j ∈ range (N % d), e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β) := by
    have h := sum_Icc_add (fun m : ℕ => e ((m : ℝ) * β)) (d * (N / d)) (N % d)
    rw [hN] at h
    exact h
  have h3 : ‖∑ j ∈ range (N % d), e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β)‖ ≤ (d : ℝ) := by
    calc ‖∑ j ∈ range (N % d), e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β)‖
        ≤ ∑ j ∈ range (N % d), ‖e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β)‖ := norm_sum_le _ _
      _ = ∑ _j ∈ range (N % d), (1 : ℝ) := sum_congr rfl (fun j _ => norm_e _)
      _ = ((N % d : ℕ) : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]
      _ ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.mod_lt N hd).le
  rw [h2]
  calc _ = ‖((d : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
            ∑ m ∈ Icc 1 (d * (N / d)), e ((m : ℝ) * β)) -
            ∑ j ∈ range (N % d), e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β)‖ := by
          congr 1
          ring
    _ ≤ ‖(d : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
            ∑ m ∈ Icc 1 (d * (N / d)), e ((m : ℝ) * β)‖ +
          ‖∑ j ∈ range (N % d), e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β)‖ := norm_sub_le _ _
    _ ≤ Real.pi * (d : ℝ) + (d : ℝ) := add_le_add h1 h3
    _ = (Real.pi + 1) * (d : ℝ) := by ring

/-- `q ∣ d`: the term of the model at `d` against its share of the main term. -/
theorem norm_major_dvd (w : ℝ) (d q a N : ℕ) (β : ℝ) (hd : 0 < d) (hq : 0 < q) (hqd : q ∣ d)
    (hdβ : |(d : ℝ) * β| ≤ 1 / 2) :
    ‖(w : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β)) -
        ((w / (d : ℝ) : ℝ) : ℂ) * expSum (fun _ => 1) N β‖ ≤ |w| * (Real.pi + 1) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : ∀ k ∈ Icc 1 (N / d),
      e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β)) = e (((d * k : ℕ) : ℝ) * β) := by
    intro k _
    obtain ⟨c, hc⟩ := hqd
    have hqq : (q : ℝ) * ((a : ℝ) / q) = (a : ℝ) := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hq']
    have h2 : ((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β) =
        ((c * k * a : ℕ) : ℝ) + ((d * k : ℕ) : ℝ) * β := by
      rw [hc]
      push_cast
      linear_combination ((c : ℝ) * (k : ℝ)) * hqq
    rw [h2, e_natCast_add]
  have hE : expSum (fun _ => 1) N β = ∑ m ∈ Icc 1 N, e ((m : ℝ) * β) := by
    unfold expSum
    exact sum_congr rfl (fun m _ => one_mul _)
  have hw : ((w / (d : ℝ) : ℝ) : ℂ) * (d : ℂ) = (w : ℂ) := by
    rw [← Complex.ofReal_natCast d, ← Complex.ofReal_mul, div_mul_cancel₀ _ hd']
  have hfac : (w : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
      ((w / (d : ℝ) : ℝ) : ℂ) * ∑ m ∈ Icc 1 N, e ((m : ℝ) * β) =
      ((w / (d : ℝ) : ℝ) : ℂ) * ((d : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
        ∑ m ∈ Icc 1 N, e ((m : ℝ) * β)) := by
    rw [mul_sub, ← mul_assoc, hw]
  rw [sum_congr rfl h1, hE, hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hdpos]
  have hC := block_compare_sharp_full d hd β hdβ N
  calc |w| / (d : ℝ) * ‖(d : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
          ∑ m ∈ Icc 1 N, e ((m : ℝ) * β)‖
      ≤ |w| / (d : ℝ) * ((Real.pi + 1) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hC (div_nonneg (abs_nonneg w) hdpos.le)
    _ = |w| * (Real.pi + 1) := by field

end ModelMajor

end Goldbach
