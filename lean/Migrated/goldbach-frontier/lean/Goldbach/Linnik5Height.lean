import Goldbach.Linnik5Defs
import Goldbach.LinnikRegion

/-!
# Linnik K = 5, module 5Q: the height of `cubic` on the kernel region

Deliverable (namespace `Goldbach`, no hypotheses): `lk5_height_of : lk5_height`, that is
`‖z ^ 3 - (43/400) z‖ ≤ 7/50` for every `z ∈ region lam`.

Notation: `x = z.re`, `y = z.im`, `v = x^2 + y^2`, `r = linear = lam^2/2`, `c = coeff3`,
`H = height5`, `u = 1 + r - x`, `w = u v`.

1. `cubic_norm_sq`: `‖cubic z‖^2 = v ((v + c)^2 - 4 c x^2)`, by `ring`.
2. A's `region_lam_curve` gives `w ≤ r`; A's `region_norm_le` gives `|x| ≤ lam`, so `u > 0`.
3. `x < 59/100`: `x^2 u ≤ w ≤ r`, while `x^2 (1 + r - x) - r ≥ 1/1000` on `[59/100, lam]`.
4. `main_identity`, by `ring` for independent real `x, v, u, r, c, H`:
   `u^3 (H^2 - v ((v+c)^2 - 4 c x^2)) = P + (r - w) M`, where
   `P = H^2 u^3 - r (r + c u)^2 + 4 c r x^2 u^2` and
   `M = r^2 + r w + w^2 + c^2 u^2 + 2 c u (r - x^2 u) + 2 c u (w - x^2 u)`.
   Both brackets of `M` are nonnegative because `x^2 u ≤ w ≤ r`.
5. `Pq_nonneg`: the quartic `Pq x = P` (at `u = 1 + r - x`) is nonnegative on `[-lam, 59/100]`.
   On each of `[-lam, 0]`, `[0, 3/10]`, `[3/10, 59/100] = [a, b]` it equals
   `Σ_k γ_k (x - a)^k (b - x)^(4-k)` with explicit positive rationals `γ_k` (scaled Bernstein
   coefficients); each identity is checked by `ring`.
No case split on the sign of `x` is needed, and no maximum principle.
-/

namespace Goldbach

open Linnik Linnik5

noncomputable section

namespace Linnik5.HeightQ

open Linnik.RegionA

/-! ### The norm of `cubic` -/

lemma cubic_re (z : ℂ) :
    (cubic z).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 - coeff3 * z.re := by
  have h3 : z ^ 3 = z * z * z := by ring
  unfold cubic
  rw [h3, Complex.sub_re, Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

lemma cubic_im (z : ℂ) :
    (cubic z).im = 3 * z.re ^ 2 * z.im - z.im ^ 3 - coeff3 * z.im := by
  have h3 : z ^ 3 = z * z * z := by ring
  unfold cubic
  rw [h3, Complex.sub_im, Complex.im_ofReal_mul]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

/-- `‖z^3 - c z‖^2 = v ((v + c)^2 - 4 c x^2)` with `v = ‖z‖^2`, `x = z.re`. -/
lemma cubic_norm_sq (z : ℂ) : ‖cubic z‖ ^ 2 =
    (z.re ^ 2 + z.im ^ 2) * ((z.re ^ 2 + z.im ^ 2 + coeff3) ^ 2 - 4 * coeff3 * z.re ^ 2) := by
  rw [Linnik.RegionA.norm_sq_eq, cubic_re, cubic_im]
  ring

/-! ### The exact identity and the monotonicity step -/

/-- The exact identity behind the bound, for independent real variables. -/
lemma main_identity (x v u r c H : ℝ) :
    u ^ 3 * (H ^ 2 - v * ((v + c) ^ 2 - 4 * c * x ^ 2)) =
      (H ^ 2 * u ^ 3 - r * (r + c * u) ^ 2 + 4 * c * r * x ^ 2 * u ^ 2) +
      (r - u * v) * (r ^ 2 + r * (u * v) + (u * v) ^ 2 + c ^ 2 * u ^ 2 +
        2 * c * u * (r - x ^ 2 * u) + 2 * c * u * (u * v - x ^ 2 * u)) := by
  ring

/-- From `x^2 ≤ v`, `u v ≤ r` and `P ≥ 0` to the bound on `‖cubic z‖^2`. -/
lemma core_bound {x v u : ℝ} (hu : 0 < u) (hxv : x ^ 2 ≤ v) (hw : u * v ≤ linear)
    (hP : 0 ≤ height5 ^ 2 * u ^ 3 - linear * (linear + coeff3 * u) ^ 2 +
      4 * coeff3 * linear * x ^ 2 * u ^ 2) :
    v * ((v + coeff3) ^ 2 - 4 * coeff3 * x ^ 2) ≤ height5 ^ 2 := by
  have hr : (0 : ℝ) ≤ linear := by norm_num [linear]
  have hc : (0 : ℝ) ≤ coeff3 := by norm_num [coeff3]
  have hv : 0 ≤ v := le_trans (sq_nonneg x) hxv
  have huv : 0 ≤ u * v := mul_nonneg hu.le hv
  have hx2u : x ^ 2 * u ≤ u * v := by
    rw [mul_comm u v]; exact mul_le_mul_of_nonneg_right hxv hu.le
  have h2cu : 0 ≤ 2 * coeff3 * u := mul_nonneg (mul_nonneg (by norm_num) hc) hu.le
  have hM : 0 ≤ linear ^ 2 + linear * (u * v) + (u * v) ^ 2 + coeff3 ^ 2 * u ^ 2 +
      2 * coeff3 * u * (linear - x ^ 2 * u) + 2 * coeff3 * u * (u * v - x ^ 2 * u) := by
    have t1 : 0 ≤ linear * (u * v) := mul_nonneg hr huv
    have t2 : 0 ≤ 2 * coeff3 * u * (linear - x ^ 2 * u) := mul_nonneg h2cu (by linarith)
    have t3 : 0 ≤ 2 * coeff3 * u * (u * v - x ^ 2 * u) := mul_nonneg h2cu (by linarith)
    have t4 : 0 ≤ linear ^ 2 := sq_nonneg _
    have t5 : 0 ≤ (u * v) ^ 2 := sq_nonneg _
    have t6 : 0 ≤ coeff3 ^ 2 * u ^ 2 := by positivity
    linarith
  have hrhs := add_nonneg hP (mul_nonneg (show 0 ≤ linear - u * v by linarith) hM)
  rw [← main_identity x v u linear coeff3 height5] at hrhs
  have h := nonneg_of_mul_nonneg_right hrhs (pow_pos hu 3)
  linarith

/-! ### Positivity of the quartic on `[-lam, 59/100]` -/

/-- The quartic of the certificate, `P(x) = H²u³ - r(r + cu)² + 4crx²u²` with `u = 1 + r - x`. -/
def Pq (x : ℝ) : ℝ :=
  height5 ^ 2 * (1 + linear - x) ^ 3 - linear * (linear + coeff3 * (1 + linear - x)) ^ 2 +
    4 * coeff3 * linear * x ^ 2 * (1 + linear - x) ^ 2

lemma quartic_comb_nonneg {s t b0 b1 b2 b3 b4 : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4) :
    0 ≤ b0 * t ^ 4 + b1 * s * t ^ 3 + b2 * s ^ 2 * t ^ 2 + b3 * s ^ 3 * t + b4 * s ^ 4 := by
  have e0 := mul_nonneg h0 (pow_nonneg ht 4)
  have e1 := mul_nonneg (mul_nonneg h1 hs) (pow_nonneg ht 3)
  have e2 := mul_nonneg (mul_nonneg h2 (pow_nonneg hs 2)) (pow_nonneg ht 2)
  have e3 := mul_nonneg (mul_nonneg h3 (pow_nonneg hs 3)) ht
  have e4 := mul_nonneg h4 (pow_nonneg hs 4)
  linarith

lemma cubic_comb_nonneg {s t b0 b1 b2 b3 : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3) :
    0 ≤ b0 * t ^ 3 + b1 * s * t ^ 2 + b2 * s ^ 2 * t + b3 * s ^ 3 := by
  have e0 := mul_nonneg h0 (pow_nonneg ht 3)
  have e1 := mul_nonneg (mul_nonneg h1 hs) (pow_nonneg ht 2)
  have e2 := mul_nonneg (mul_nonneg h2 (pow_nonneg hs 2)) ht
  have e3 := mul_nonneg h3 (pow_nonneg hs 3)
  linarith

/-- `P ≥ 0` on `[-lam, 0]`. -/
lemma Pq_nonneg_neg {x : ℝ} (h1 : -(82 / 125) ≤ x) (h2 : x ≤ 0) : 0 ≤ Pq x := by
  have key : Pq x =
      43968364182926043247 / 35322012500000000000 * (0 - x) ^ 4 +
      630478278025463123 / 275953222656250000 * (x + 82 / 125) * (0 - x) ^ 3 +
      27132502398992908561 / 17661006250000000000 * (x + 82 / 125) ^ 2 * (0 - x) ^ 2 +
      200808494366049 / 441525156250000 * (x + 82 / 125) ^ 3 * (0 - x) +
      2880962997502943 / 56515220000000000 * (x + 82 / 125) ^ 4 := by
    unfold Pq height5 linear coeff3
    ring
  rw [key]
  exact quartic_comb_nonneg (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `P ≥ 0` on `[0, 3/10]`. -/
lemma Pq_nonneg_mid {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 3 / 10) : 0 ≤ Pq x := by
  have key : Pq x =
      2880962997502943 / 2471923828125000 * (3 / 10 - x) ^ 4 +
      5039262681089897 / 2471923828125000 * (x - 0) * (3 / 10 - x) ^ 3 +
      4638158786618953 / 3295898437500000 * (x - 0) ^ 2 * (3 / 10 - x) ^ 2 +
      2698025439766021 / 4943847656250000 * (x - 0) ^ 3 * (3 / 10 - x) +
      1029604972772999 / 9887695312500000 * (x - 0) ^ 4 := by
    unfold Pq height5 linear coeff3
    ring
  rw [key]
  exact quartic_comb_nonneg (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `P ≥ 0` on `[3/10, 59/100]`; the minimum `P(59/100) ≈ 2.2·10⁻⁴` is at the right end. -/
lemma Pq_nonneg_high {x : ℝ} (h1 : 3 / 10 ≤ x) (h2 : x ≤ 59 / 100) : 0 ≤ Pq x := by
  have key : Pq x =
      1029604972772999 / 8633801269531250 * (59 / 100 - x) ^ 4 +
      14416883011333091 / 43169006347656250 * (x - 3 / 10) * (59 / 100 - x) ^ 3 +
      612052768370944883 / 863380126953125000 * (x - 3 / 10) ^ 2 * (59 / 100 - x) ^ 2 +
      186840061077799453 / 431690063476562500 * (x - 3 / 10) ^ 3 * (59 / 100 - x) +
      26886380051203443 / 863380126953125000 * (x - 3 / 10) ^ 4 := by
    unfold Pq height5 linear coeff3
    ring
  rw [key]
  exact quartic_comb_nonneg (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma Pq_nonneg {x : ℝ} (h1 : -(82 / 125) ≤ x) (h2 : x ≤ 59 / 100) : 0 ≤ Pq x := by
  rcases le_or_gt x 0 with h | h
  · exact Pq_nonneg_neg h1 h
  rcases le_or_gt x (3 / 10) with h' | h'
  · exact Pq_nonneg_mid h.le h'
  · exact Pq_nonneg_high h'.le h2

/-! ### The cut `Re z < 59/100` -/

/-- `x^2 (1 + r - x) - r ≥ 1/1000` on `[59/100, lam]`. -/
lemma cut_gap {x : ℝ} (h1 : 59 / 100 ≤ x) (h2 : x ≤ 82 / 125) :
    1 / 1000 ≤ x ^ 2 * (1 + linear - x) - linear := by
  have key : x ^ 2 * (1 + linear - x) - linear - 1 / 1000 =
      908113 / 179685 * (82 / 125 - x) ^ 3 +
      31325444 / 299475 * (x - 59 / 100) * (82 / 125 - x) ^ 2 +
      277963864 / 1497375 * (x - 59 / 100) ^ 2 * (82 / 125 - x) +
      382220632 / 4492125 * (x - 59 / 100) ^ 3 := by
    unfold linear
    ring
  have h : 0 ≤ x ^ 2 * (1 + linear - x) - linear - 1 / 1000 := by
    rw [key]
    exact cubic_comb_nonneg (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  linarith

/-! ### Assembly -/

/-- The squared bound `‖cubic z‖^2 ≤ (7/50)^2` on `region lam`. -/
theorem cubic_norm_sq_le {z : ℂ} (hz : z ∈ region lam) : ‖cubic z‖ ^ 2 ≤ height5 ^ 2 := by
  have hnorm : ‖z‖ ≤ lam := region_norm_le lam_pos.le hz
  have hcurve := region_lam_curve hz
  have hxabs : |z.re| ≤ lam := (Complex.abs_re_le_norm z).trans hnorm
  have hxl : z.re ≤ 82 / 125 := by
    have := (abs_le.1 hxabs).2
    unfold lam at this
    exact this
  have hxg : -(82 / 125) ≤ z.re := by
    have := (abs_le.1 hxabs).1
    unfold lam at this
    exact this
  have hu : 0 < 1 + linear - z.re := by
    unfold linear
    linarith
  have hxv : z.re ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
    have := sq_nonneg z.im
    linarith
  have hw : (1 + linear - z.re) * (z.re ^ 2 + z.im ^ 2) ≤ linear := by
    rw [mul_comm]
    exact hcurve
  have hcut : z.re < 59 / 100 := by
    by_contra hge
    have h1 := cut_gap (not_lt.1 hge) hxl
    have h2 : z.re ^ 2 * (1 + linear - z.re) ≤ (z.re ^ 2 + z.im ^ 2) * (1 + linear - z.re) :=
      mul_le_mul_of_nonneg_right hxv hu.le
    linarith
  have hP : 0 ≤ Pq z.re := Pq_nonneg hxg hcut.le
  rw [cubic_norm_sq]
  exact core_bound hu hxv hw hP

end Linnik5.HeightQ

open Linnik5.HeightQ

/-- Module 5Q: `‖z^3 - (43/400) z‖ ≤ 7/50` on the kernel region `region lam`. -/
theorem lk5_height_of : lk5_height := by
  unfold lk5_height
  intro z hz
  have h := cubic_norm_sq_le hz
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num [height5])).1 h

end

end Goldbach
