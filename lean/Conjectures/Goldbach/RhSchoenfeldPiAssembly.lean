import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensSmallRangeCert

/-!
Schoenfeld (1976, Corollary 1) prime-counting bound under GRH/RH:
for all x >= 2657, |pi(x) - (Li(x) + li(2))| <= sqrt(x) * log(x) / (8 * pi).

Proof structure:
1. Finite range [2657, 2^24]: a certified kernel bitmask sieve with SWAR popcount,
   incremental rational-log bounds, and convex midpoint/trapezoid Li integration
   verifies the Schoenfeld bound on [2657, 2^24] and anchors the adjusted discrepancy
   |pi(2^24) - Li(2^24) - li(2) - (theta(2^24) - 2^24) / log(2^24)| <= 80.
2. Analytic tail [2^24, infty): using Conjectures.Goldbach.RhSchoenfeldPsi at
   smoothing scale B = 2 * sqrt(n) / 5 together with Mathlib's Costa Pereira
   prime-power inequality and Abel summation from 2^24 closes all x >= 2^24.

References:
- L. Schoenfeld, Sharper bounds for the Chebyshev functions theta(x) and psi(x). II,
  Math. Comp. 30 (1976), 337-360.
- Conjectures.Goldbach.RhSchoenfeldPsi (PR #4824, Apache-2.0) for the RH explicit
  formula, zero-sum bound zeroSumW_le_of_RH', and functional-equation reflection.
- Conjectures.Goldbach.MertensSmallRangeCert (Apache-2.0) for eulerMascheroniConstant
  enclosure gamma_bounds.
- Discussion #5091 and PR #5033 / PR #5147 (Apache-2.0) for the adjusted-discrepancy
  anchoring and Costa Pereira prime-power idea.
-/

namespace SchoenfeldPiAssembly

open Real MeasureTheory Chebyshev

noncomputable def li2Val : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log 2) +
    ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))

-- ============================================================================
-- Section 1: Elementary log increment bounds & convex Li midpoint/trapezoid
-- ============================================================================

def S : ℕ := 1000000000

def dLogLo (u v : ℕ) : ℕ :=
  let d := u - v
  let s := u + v
  (2 * S * d) / s + (2 * S * d * d * d) / (3 * s * s * s)

def dLogHi (u v : ℕ) : ℕ :=
  let d := u - v
  let s := u + v
  let d2 := d * d
  let d3 := d2 * d
  let s3 := s * s * s
  (2 * S * d) / s + (2 * S * d3) / (3 * s3) + (S * d3 * d2) / (10 * u * v * s3) + 3

private lemma log_ratio_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t + 2 * t ^ 3 / 3 ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x - 2 * x ^ 3 / 3
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * x ^ 4 / (1 - x ^ 2)) x := by
    intro x hx
    have h1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
    have h2 : (0 : ℝ) < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1.ne'
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x := by
      have h := ((hasDerivAt_id' x).const_sub 1).log h2.ne'
      simpa using h
    have hd3 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hd4 : HasDerivAt (fun x : ℝ => 2 * x ^ 3 / 3) (2 * x ^ 2) x := by
      have h := ((hasDerivAt_pow 3 x).const_mul 2).div_const 3
      convert h using 1; ring
    have hcomb := ((hd1.sub hd2).sub hd3).sub hd4
    convert hcomb using 1
    have h12 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith
    field_simp [h1.ne', h2.ne', h12]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro x hx
      exact (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      positivity
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  dsimp [g] at h0
  linarith

private lemma log_ratio_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 2 * t ^ 3 / 3 + 2 * t ^ 5 / (5 * (1 - t ^ 2)) := by
  let h : ℝ → ℝ := fun x =>
    2 * x + 2 * x ^ 3 / 3 + 2 * x ^ 5 / (5 * (1 - x ^ 2)) - Real.log (1 + x) + Real.log (1 - x)
  have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt h (4 * x ^ 6 / (5 * (1 - x ^ 2) ^ 2)) x := by
    intro x hx
    have h1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
    have h2 : (0 : ℝ) < 1 - x := by linarith [hx.2]
    have h12 : (0 : ℝ) < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hd2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3 / 3) (2 * x ^ 2) x := by
      have := ((hasDerivAt_pow 3 x).const_mul 2).div_const 3
      convert this using 1; ring
    have hd3n : HasDerivAt (fun x : ℝ => 2 * x ^ 5) (10 * x ^ 4) x := by
      have := (hasDerivAt_pow 5 x).const_mul 2
      convert this using 1; ring
    have hd3d : HasDerivAt (fun x : ℝ => 5 * (1 - x ^ 2)) (-10 * x) x := by
      have := ((hasDerivAt_pow 2 x).const_sub 1).const_mul 5
      convert this using 1; ring
    have hd3 := hd3n.div hd3d (by positivity)
    have hd4 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1.ne'
    have hd5 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x := by
      have h := ((hasDerivAt_id' x).const_sub 1).log h2.ne'
      simpa using h
    have hcomb := (((hd1.add hd2).add hd3).sub hd4).add hd5
    convert hcomb using 1
    field_simp [h1.ne', h2.ne', h12.ne']
    ring
  have hmono : MonotoneOn h (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro x hx
      exact (hh_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hh_deriv x hx').deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      positivity
  have h0 : h 0 ≤ h t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at h0
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  dsimp [h] at h0
  linarith

private lemma nat_div_le_real_div (A B : ℕ) (hB : 0 < B) :
    ((A / B : ℕ) : ℝ) ≤ (A : ℝ) / (B : ℝ) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  rw [le_div_iff₀ hBR]
  have h : A / B * B ≤ A := Nat.div_mul_le_self A B
  exact_mod_cast h

private lemma real_div_le_nat_div_add_one (A B : ℕ) (hB : 0 < B) :
    (A : ℝ) / (B : ℝ) ≤ ((A / B : ℕ) : ℝ) + 1 := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  rw [div_le_iff₀ hBR]
  have h : A ≤ (A / B + 1) * B := by
    have := Nat.lt_mul_div_succ A hB
    rw [Nat.mul_comm] at this
    omega
  exact_mod_cast h

private lemma dLog_bounds {u v : ℕ} (hv : 0 < v) (hvu : v ≤ u) :
    (dLogLo u v : ℝ) / (S : ℝ) ≤ Real.log ((u : ℝ) / (v : ℝ)) ∧
      Real.log ((u : ℝ) / (v : ℝ)) ≤ (dLogHi u v : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hvuR : (v : ℝ) ≤ u := by exact_mod_cast hvu
  have huR : (0 : ℝ) < u := lt_of_lt_of_le hvR hvuR
  have hsR : (0 : ℝ) < (u : ℝ) + v := by linarith
  let t : ℝ := ((u : ℝ) - v) / ((u : ℝ) + v)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hsR.le
  have ht1 : t < 1 := by
    rw [div_lt_one hsR]; linarith
  have hratio : (1 + t) / (1 - t) = (u : ℝ) / (v : ℝ) := by
    have h1mt : (1 : ℝ) - t ≠ 0 := by linarith
    rw [div_eq_div_iff h1mt hvR.ne']
    dsimp [t]
    field_simp [hsR.ne']
    ring
  have hd_cast : ((u - v : ℕ) : ℝ) = (u : ℝ) - v := Nat.cast_sub hvu
  have hs_cast : ((u + v : ℕ) : ℝ) = (u : ℝ) + v := Nat.cast_add u v
  have hpos_s : 0 < u + v := by omega
  have hpos_3s3 : 0 < 3 * (u + v) * (u + v) * (u + v) := by positivity
  have hpos_10 : 0 < 10 * u * v * ((u + v) * (u + v) * (u + v)) := by
    have hu : 0 < u := lt_of_lt_of_le hv hvu
    positivity
  have hterm1 : 2 * (S : ℝ) * t = ((2 * S * (u - v) : ℕ) : ℝ) / ((u + v : ℕ) : ℝ) := by
    dsimp [t]; push_cast [hd_cast, hs_cast]; ring
  have hterm2 : 2 * (S : ℝ) * t ^ 3 / 3 =
      ((2 * S * (u - v) * (u - v) * (u - v) : ℕ) : ℝ) /
        ((3 * (u + v) * (u + v) * (u + v) : ℕ) : ℝ) := by
    dsimp [t]; push_cast [hd_cast, hs_cast]; field_simp [hsR.ne']
  have hterm3 : 2 * (S : ℝ) * t ^ 5 / (5 * (1 - t ^ 2)) =
      ((S * ((u - v) * (u - v) * (u - v)) * ((u - v) * (u - v)) : ℕ) : ℝ) /
        ((10 * u * v * ((u + v) * (u + v) * (u + v)) : ℕ) : ℝ) := by
    dsimp [t]
    have h1mt2 : 1 - (((u : ℝ) - v) / ((u : ℝ) + v)) ^ 2 =
        4 * (u : ℝ) * v / ((u : ℝ) + v) ^ 2 := by
      field_simp [hsR.ne']; ring
    rw [h1mt2]
    push_cast [hd_cast, hs_cast]
    field_simp [hsR.ne', huR.ne', hvR.ne']
    ring
  constructor
  · rw [div_le_iff₀ hS]
    have hlow := log_ratio_lower ht0 ht1
    rw [hratio] at hlow
    have hlowS : 2 * (S : ℝ) * t + 2 * (S : ℝ) * t ^ 3 / 3 ≤ Real.log ((u : ℝ) / (v : ℝ)) * (S : ℝ) := by
      nlinarith
    have h1 := nat_div_le_real_div (2 * S * (u - v)) (u + v) hpos_s
    have h2 := nat_div_le_real_div (2 * S * (u - v) * (u - v) * (u - v))
      (3 * (u + v) * (u + v) * (u + v)) hpos_3s3
    unfold dLogLo
    push_cast
    linarith
  · rw [le_div_iff₀ hS]
    have hup := log_ratio_upper ht0 ht1
    rw [hratio] at hup
    have hupS : Real.log ((u : ℝ) / (v : ℝ)) * (S : ℝ) ≤
        2 * (S : ℝ) * t + 2 * (S : ℝ) * t ^ 3 / 3 + 2 * (S : ℝ) * t ^ 5 / (5 * (1 - t ^ 2)) := by
      have hm := mul_le_mul_of_nonneg_right hup hS.le
      linarith [show (2 * t + 2 * t ^ 3 / 3 + 2 * t ^ 5 / (5 * (1 - t ^ 2))) * (S : ℝ) =
        2 * (S : ℝ) * t + 2 * (S : ℝ) * t ^ 3 / 3 + 2 * (S : ℝ) * t ^ 5 / (5 * (1 - t ^ 2)) by ring]
    have hnum2 : 2 * S * (u - v) * (u - v) * (u - v) = 2 * S * ((u - v) * (u - v) * (u - v)) := by ring
    have hden2 : 3 * (u + v) * (u + v) * (u + v) = 3 * ((u + v) * (u + v) * (u + v)) := by ring
    rw [hnum2, hden2] at hterm2
    have hpos_3s3' : 0 < 3 * ((u + v) * (u + v) * (u + v)) := by rw [← hden2]; exact hpos_3s3
    have h1 := real_div_le_nat_div_add_one (2 * S * (u - v)) (u + v) hpos_s
    have h2 := real_div_le_nat_div_add_one (2 * S * ((u - v) * (u - v) * (u - v)))
      (3 * ((u + v) * (u + v) * (u + v))) hpos_3s3'
    have h3 := real_div_le_nat_div_add_one
      (S * ((u - v) * (u - v) * (u - v)) * ((u - v) * (u - v)))
      (10 * u * v * ((u + v) * (u + v) * (u + v))) hpos_10
    unfold dLogHi
    dsimp only
    push_cast
    linarith

private lemma inv_log_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro t ht
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith [ht.1]))
    (Real.log_pos (by linarith [ht.1])).ne').continuousWithinAt

private lemma hasDerivAt_inv_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => 1 / Real.log t) (-(1 / (x * Real.log x ^ 2))) x := by
  have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have h := (Real.hasDerivAt_log hx0.ne').inv hl
  convert h using 1
  · ext t; simp [one_div]
  · field_simp [hx0.ne', hl]

private lemma inv_log_deriv_mono :
    MonotoneOn (fun x : ℝ => -(1 / (x * Real.log x ^ 2))) (Set.Ioi (1 : ℝ)) := by
  intro x hx y hy hxy
  simp only [neg_le_neg_iff]
  have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
  have hy0 : (0 : ℝ) < y := lt_trans zero_lt_one hy
  have hxl : (0 : ℝ) < Real.log x := Real.log_pos hx
  have hyl : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hden : x * Real.log x ^ 2 ≤ y * Real.log y ^ 2 := by gcongr
  exact one_div_le_one_div_of_le (by positivity) hden

private lemma inv_log_tangent_le {m t : ℝ} (hm : 1 < m) (ht : 1 < t) :
    1 / Real.log m + (-(1 / (m * Real.log m ^ 2))) * (t - m) ≤ 1 / Real.log t := by
  let f : ℝ → ℝ := fun x => 1 / Real.log x
  let d : ℝ → ℝ := fun x => -(1 / (x * Real.log x ^ 2))
  let φ : ℝ → ℝ := fun x => f x - f m - d m * (x - m)
  have hφd : ∀ x : ℝ, 1 < x → HasDerivAt φ (d x - d m) x := by
    intro x hx
    have h1 := hasDerivAt_inv_log hx
    have h2 : HasDerivAt (fun x : ℝ => d m * (x - m)) (d m) x := by
      simpa using ((hasDerivAt_id x).sub_const m).const_mul (d m)
    exact (h1.sub_const (f m)).sub h2
  have hφm : φ m = 0 := by simp [φ]
  rcases le_total m t with hmt | htm
  · have hmono : MonotoneOn φ (Set.Icc m t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc m t) ?_ ?_ ?_
      · intro x hx
        exact (hφd x (lt_of_lt_of_le hm hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        exact (hφd x (lt_of_lt_of_le hm (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hφd x (lt_of_lt_of_le hm hx'.1)).deriv, sub_nonneg]
        exact inv_log_deriv_mono hm (lt_of_lt_of_le hm hx'.1) hx'.1
    have h0 := hmono ⟨le_rfl, hmt⟩ ⟨hmt, le_rfl⟩ hmt
    rw [hφm] at h0
    dsimp [φ, f, d] at h0
    linarith
  · have hanti : AntitoneOn φ (Set.Icc t m) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t m) ?_ ?_ ?_
      · intro x hx
        exact (hφd x (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        exact (hφd x (lt_of_lt_of_le ht (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hφd x (lt_of_lt_of_le ht hx'.1)).deriv, sub_nonpos]
        exact inv_log_deriv_mono (lt_of_lt_of_le ht hx'.1) hm hx'.2
    have h0 := hanti ⟨le_rfl, htm⟩ ⟨htm, le_rfl⟩ htm
    rw [hφm] at h0
    dsimp [φ, f, d] at h0
    linarith

private lemma inv_log_secant_ge {a b t : ℝ} (ha : 1 < a) (hab : a < b) (ht : t ∈ Set.Icc a b) :
    1 / Real.log t ≤ 1 / Real.log a +
      ((1 / Real.log b - 1 / Real.log a) / (b - a)) * (t - a) := by
  let f : ℝ → ℝ := fun x => 1 / Real.log x
  let d : ℝ → ℝ := fun x => -(1 / (x * Real.log x ^ 2))
  let s : ℝ := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x => f x - f a - s * (x - a)
  have hga : g a = 0 := by simp [g]
  have hgb : g b = 0 := by
    dsimp [g, s]
    have hne : b - a ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hgd : ∀ x : ℝ, 1 < x → HasDerivAt g (d x - s) x := by
    intro x hx
    have h1 := hasDerivAt_inv_log hx
    have h2 : HasDerivAt (fun x : ℝ => s * (x - a)) s x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul s
    exact (h1.sub_const (f a)).sub h2
  have hgle : g t ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hat : a < t := by
      rcases eq_or_lt_of_le ht.1 with rfl | h
      · linarith
      · exact h
    have htb : t < b := by
      rcases eq_or_lt_of_le ht.2 with rfl | h
      · linarith
      · exact h
    have hcont1 : ContinuousOn g (Set.Icc a t) := fun x hx =>
      (hgd x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hdiff1 : ∀ x ∈ Set.Ioo a t, HasDerivAt g (d x - s) x := fun x hx =>
      hgd x (lt_trans ha hx.1)
    obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope g (fun x => d x - s) hat hcont1 hdiff1
    have hcont2 : ContinuousOn g (Set.Icc t b) := fun x hx =>
      (hgd x (lt_trans ha (lt_of_lt_of_le hat hx.1))).continuousAt.continuousWithinAt
    have hdiff2 : ∀ x ∈ Set.Ioo t b, HasDerivAt g (d x - s) x := fun x hx =>
      hgd x (lt_trans ha (lt_trans hat hx.1))
    obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope g (fun x => d x - s) htb hcont2 hdiff2
    rw [hga, sub_zero] at hslope1
    rw [hgb, zero_sub] at hslope2
    have hpos1 : 0 < d c1 - s := by rw [hslope1]; exact div_pos hgt (by linarith)
    have hneg2 : d c2 - s < 0 := by rw [hslope2]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hle : d c1 ≤ d c2 := inv_log_deriv_mono (lt_trans ha hc1.1)
      (lt_trans ha (lt_trans hat hc2.1)) (le_of_lt (lt_trans hc1.2 hc2.1))
    linarith
  dsimp [g, f, s] at hgle
  linarith

private lemma inv_log_midpoint_le {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b - a) / Real.log ((a + b) / 2) ≤ ∫ t in a..b, 1 / Real.log t := by
  let m : ℝ := (a + b) / 2
  have hm : 1 < m := by dsimp [m]; linarith
  let c : ℝ := -(1 / (m * Real.log m ^ 2))
  have hint_lin : IntervalIntegrable (fun t : ℝ => 1 / Real.log m + c * (t - m)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hval : (∫ t in a..b, (1 / Real.log m + c * (t - m))) = (b - a) / Real.log m := by
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => x / Real.log m + c * ((x - m) ^ 2 / 2))
          (1 / Real.log m + c * (t - m)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x / Real.log m) (1 / Real.log m) t := by
        simpa using (hasDerivAt_id t).div_const (Real.log m)
      have h2 : HasDerivAt (fun x : ℝ => c * ((x - m) ^ 2 / 2)) (c * (t - m)) t := by
        have h : HasDerivAt (fun x : ℝ => (x - m) ^ 2) ((2 : ℕ) * (t - m) ^ (2 - 1) * 1) t :=
          ((hasDerivAt_id' t).sub_const m).pow 2
        convert (h.div_const 2).const_mul c using 1
        norm_num
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lin]
    dsimp [m]
    ring
  rw [← hval]
  exact intervalIntegral.integral_mono_on hab hint_lin (inv_log_integrable ha hab) fun t ht =>
    inv_log_tangent_le hm (lt_of_lt_of_le ha ht.1)

private lemma inv_log_le_trapezoid {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / Real.log t ≤ (b - a) / 2 * (1 / Real.log a + 1 / Real.log b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let s : ℝ := (1 / Real.log b - 1 / Real.log a) / (b - a)
  have hint_lin : IntervalIntegrable (fun t : ℝ => 1 / Real.log a + s * (t - a)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hval : (∫ t in a..b, (1 / Real.log a + s * (t - a))) =
      (b - a) / 2 * (1 / Real.log a + 1 / Real.log b) := by
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => x / Real.log a + s * ((x - a) ^ 2 / 2))
          (1 / Real.log a + s * (t - a)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x / Real.log a) (1 / Real.log a) t := by
        simpa using (hasDerivAt_id t).div_const (Real.log a)
      have h2 : HasDerivAt (fun x : ℝ => s * ((x - a) ^ 2 / 2)) (s * (t - a)) t := by
        have h : HasDerivAt (fun x : ℝ => (x - a) ^ 2) ((2 : ℕ) * (t - a) ^ (2 - 1) * 1) t :=
          ((hasDerivAt_id' t).sub_const a).pow 2
        convert (h.div_const 2).const_mul s using 1
        norm_num
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lin]
    dsimp [s]
    have hne : b - a ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [← hval]
  exact intervalIntegral.integral_mono_on hab (inv_log_integrable ha hab) hint_lin fun t ht =>
    inv_log_secant_ge ha hlt ht

-- ============================================================================
-- Section 2: Certified bounds on li(2) and theta(16)
-- ============================================================================

private lemma log_log_two_bounds :
    (-0.36651293 : ℝ) ≤ Real.log (Real.log 2) ∧ Real.log (Real.log 2) ≤ (-0.36651291 : ℝ) := by
  set L : ℝ := Real.log 2
  have hL1 : (0.6931471803 : ℝ) < L := Real.log_two_gt_d9
  have hL2 : L < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hL0 : 0 < L := by linarith
  have h2L2_lo : (960906027 : ℝ) / 1000000000 ≤ 2 * L ^ 2 := by nlinarith
  have h2L2_hi : 2 * L ^ 2 ≤ (960906029 : ℝ) / 1000000000 := by nlinarith
  have hinv_lo : (1000000000 : ℝ) / 960906029 ≤ 1 / (2 * L ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hinv_hi : 1 / (2 * L ^ 2) ≤ (1000000000 : ℝ) / 960906027 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hA := (dLog_bounds (u := 1000000000) (v := 960906029) (by decide) (by decide)).1
  have hB := (dLog_bounds (u := 1000000000) (v := 960906027) (by decide) (by decide)).2
  have hA_val : (39878657 : ℝ) / (S : ℝ) ≤ (dLogLo 1000000000 960906029 : ℝ) / (S : ℝ) := by
    have : (39878657 : ℝ) ≤ (dLogLo 1000000000 960906029 : ℝ) := by
      exact_mod_cast (by decide : 39878657 ≤ dLogLo 1000000000 960906029)
    gcongr
  have hB_val : (dLogHi 1000000000 960906027 : ℝ) / (S : ℝ) ≤ (39878663 : ℝ) / (S : ℝ) := by
    have : (dLogHi 1000000000 960906027 : ℝ) ≤ (39878663 : ℝ) := by
      exact_mod_cast (by decide : dLogHi 1000000000 960906027 ≤ 39878663)
    gcongr
  have hlog_lo : (39878657 : ℝ) / (S : ℝ) ≤ Real.log (1 / (2 * L ^ 2)) :=
    (hA_val.trans hA).trans (Real.log_le_log (by norm_num) hinv_lo)
  have hlog_hi : Real.log (1 / (2 * L ^ 2)) ≤ (39878663 : ℝ) / (S : ℝ) :=
    (Real.log_le_log (by positivity) hinv_hi).trans (hB.trans hB_val)
  have hid : Real.log (1 / (2 * L ^ 2)) = -L - 2 * Real.log L := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hid] at hlog_lo hlog_hi
  norm_num [S] at hlog_lo hlog_hi
  constructor <;> linarith

private lemma li2_series_bounds :
    let f : ℕ → ℝ := fun k => (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
    (0.83446102 : ℝ) ≤ ∑' k : ℕ, f k ∧ ∑' k : ℕ, f k ≤ (0.83446105 : ℝ) := by
  intro f
  set L : ℝ := Real.log 2
  have hL1 : (0.6931471803 : ℝ) < L := Real.log_two_gt_d9
  have hL2 : L < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hL0 : 0 ≤ L := by linarith
  have hL7 : L ≤ 7 / 10 := by linarith
  have hfac_ge : ∀ m : ℕ, 9 * Nat.factorial 9 * 9 ^ m ≤ (m + 9) * Nat.factorial (m + 9) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : Nat.factorial (m + 1 + 9) = (m + 10) * Nat.factorial (m + 9) := by
        rw [show m + 1 + 9 = (m + 9) + 1 by omega, Nat.factorial_succ]
      rw [h1, pow_succ]
      have h2 : 9 ≤ m + 10 := by omega
      have h3 : m + 9 ≤ m + 1 + 9 := by omega
      calc 9 * Nat.factorial 9 * (9 ^ m * 9)
          = (9 * Nat.factorial 9 * 9 ^ m) * 9 := by ring
        _ ≤ ((m + 9) * Nat.factorial (m + 9)) * (m + 10) := Nat.mul_le_mul ih h2
        _ ≤ ((m + 1 + 9) * Nat.factorial (m + 9)) * (m + 10) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
        _ = (m + 1 + 9) * ((m + 10) * Nat.factorial (m + 9)) := by ring
  let g : ℕ → ℝ := fun m => ((7 / 10 : ℝ) ^ 9 / (9 * (Nat.factorial 9 : ℝ))) * (7 / 90 : ℝ) ^ m
  have hsum_g : Summable g :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_le : ∀ m : ℕ, f (m + 8) ≤ g m := by
    intro m
    dsimp [f, g]
    have hnum : L ^ (m + 8 + 1) ≤ (7 / 10 : ℝ) ^ 9 * (7 / 10 : ℝ) ^ m := by
      rw [show m + 8 + 1 = 9 + m by omega, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hL0 hL7 9) (pow_le_pow_left₀ hL0 hL7 m)
        (by positivity) (by positivity)
    have hden_nat : 9 * Nat.factorial 9 * 9 ^ m ≤ (m + 8 + 1) * Nat.factorial (m + 8 + 1) := by
      simpa [show m + 8 + 1 = m + 9 by omega] using hfac_ge m
    have hden : (9 : ℝ) * (Nat.factorial 9 : ℝ) * (9 : ℝ) ^ m ≤
        ((m + 8 + 1 : ℕ) : ℝ) * ((m + 8 + 1).factorial : ℝ) := by
      exact_mod_cast hden_nat
    have hden_pos : (0 : ℝ) < 9 * (Nat.factorial 9 : ℝ) * (9 : ℝ) ^ m := by positivity
    calc L ^ (m + 8 + 1) / (((m + 8 + 1 : ℕ) : ℝ) * ((m + 8 + 1).factorial : ℝ))
        ≤ ((7 / 10 : ℝ) ^ 9 * (7 / 10 : ℝ) ^ m) /
            ((9 : ℝ) * (Nat.factorial 9 : ℝ) * (9 : ℝ) ^ m) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
      _ = ((7 / 10 : ℝ) ^ 9 / (9 * (Nat.factorial 9 : ℝ))) * (7 / 90 : ℝ) ^ m := by
          rw [show (7 / 90 : ℝ) = (7 / 10 : ℝ) * (9 : ℝ)⁻¹ by norm_num, mul_pow, inv_pow]
          ring
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k => by dsimp [f]; positivity
  have hsum_tail : Summable (fun m => f (m + 8)) :=
    Summable.of_nonneg_of_le (fun m => hf_nn (m + 8)) htail_le hsum_g
  have hsum_f : Summable f := (summable_nat_add_iff 8).mp hsum_tail
  have hsplit : ∑' k : ℕ, f k = (∑ k ∈ Finset.range 8, f k) + ∑' m : ℕ, f (m + 8) :=
    (hsum_f.sum_add_tsum_nat_add 8).symm
  have htail_nn : 0 ≤ ∑' m : ℕ, f (m + 8) := tsum_nonneg (fun m => hf_nn (m + 8))
  have htail_ub : ∑' m : ℕ, f (m + 8) ≤ (2e-8 : ℝ) := by
    have h1 := hsum_tail.tsum_le_tsum htail_le hsum_g
    have h2 : ∑' m : ℕ, g m =
        ((7 / 10 : ℝ) ^ 9 / (9 * (Nat.factorial 9 : ℝ))) * (1 - 7 / 90 : ℝ)⁻¹ := by
      dsimp [g]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    rw [h2] at h1
    have h3 : ((7 / 10 : ℝ) ^ 9 / (9 * (Nat.factorial 9 : ℝ))) * (1 - 7 / 90 : ℝ)⁻¹ ≤ (2e-8 : ℝ) := by
      norm_num [Nat.factorial]
    exact h1.trans h3
  have hsum8_lo : (0.83446102 : ℝ) ≤ ∑ k ∈ Finset.range 8, f k := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, f]
    have h0 : (0.6931471803 : ℝ) ^ 1 ≤ (Real.log 2) ^ 1 := pow_le_pow_left₀ (by norm_num) hL1.le 1
    have h1 : (0.6931471803 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hL1.le 2
    have h2 : (0.6931471803 : ℝ) ^ 3 ≤ (Real.log 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hL1.le 3
    have h3 : (0.6931471803 : ℝ) ^ 4 ≤ (Real.log 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hL1.le 4
    have h4 : (0.6931471803 : ℝ) ^ 5 ≤ (Real.log 2) ^ 5 := pow_le_pow_left₀ (by norm_num) hL1.le 5
    have h5 : (0.6931471803 : ℝ) ^ 6 ≤ (Real.log 2) ^ 6 := pow_le_pow_left₀ (by norm_num) hL1.le 6
    have h6 : (0.6931471803 : ℝ) ^ 7 ≤ (Real.log 2) ^ 7 := pow_le_pow_left₀ (by norm_num) hL1.le 7
    have h7 : (0.6931471803 : ℝ) ^ 8 ≤ (Real.log 2) ^ 8 := pow_le_pow_left₀ (by norm_num) hL1.le 8
    norm_num [Nat.factorial] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    linarith
  have hsum8_hi : ∑ k ∈ Finset.range 8, f k ≤ (0.83446103 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, f]
    have h0 : (Real.log 2) ^ 1 ≤ (0.6931471808 : ℝ) ^ 1 := pow_le_pow_left₀ hL0 hL2.le 1
    have h1 : (Real.log 2) ^ 2 ≤ (0.6931471808 : ℝ) ^ 2 := pow_le_pow_left₀ hL0 hL2.le 2
    have h2 : (Real.log 2) ^ 3 ≤ (0.6931471808 : ℝ) ^ 3 := pow_le_pow_left₀ hL0 hL2.le 3
    have h3 : (Real.log 2) ^ 4 ≤ (0.6931471808 : ℝ) ^ 4 := pow_le_pow_left₀ hL0 hL2.le 4
    have h4 : (Real.log 2) ^ 5 ≤ (0.6931471808 : ℝ) ^ 5 := pow_le_pow_left₀ hL0 hL2.le 5
    have h5 : (Real.log 2) ^ 6 ≤ (0.6931471808 : ℝ) ^ 6 := pow_le_pow_left₀ hL0 hL2.le 6
    have h6 : (Real.log 2) ^ 7 ≤ (0.6931471808 : ℝ) ^ 7 := pow_le_pow_left₀ hL0 hL2.le 7
    have h7 : (Real.log 2) ^ 8 ≤ (0.6931471808 : ℝ) ^ 8 := pow_le_pow_left₀ hL0 hL2.le 8
    norm_num [Nat.factorial] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    linarith
  rw [hsplit]
  constructor <;> linarith

private lemma li2Val_bounds :
    (1045163700 : ℝ) / (S : ℝ) ≤ li2Val ∧ li2Val ≤ (1045163900 : ℝ) / (S : ℝ) := by
  obtain ⟨hg1, hg2⟩ := SmallRangeInputs.MertensGamma.gamma_bounds
  obtain ⟨hl1, hl2⟩ := log_log_two_bounds
  obtain ⟨hs1, hs2⟩ := li2_series_bounds
  dsimp only at hs1 hs2
  unfold li2Val
  have hS : (S : ℝ) = 1000000000 := by norm_num [S]
  rw [hS]
  constructor <;> linarith

private lemma theta_16_bounds :
    (10309952000 : ℝ) / (S : ℝ) ≤ Chebyshev.theta 16 ∧
      Chebyshev.theta 16 ≤ (10309952300 : ℝ) / (S : ℝ) := by
  have hθ : Chebyshev.theta 16 = Real.log (30030 : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial]
    have hfl : (⌊(16 : ℝ)⌋₊ : ℕ) = 16 := by norm_num
    rw [hfl]
    have hp : primorial 16 = 30030 := by decide
    rw [hp]
    norm_num
  rw [hθ]
  have hid : Real.log (30030 : ℝ) = 15 * Real.log 2 - Real.log ((32768 : ℝ) / 30030) := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  rw [hid]
  obtain ⟨hlo, hhi⟩ := dLog_bounds (u := 32768) (v := 30030) (by decide) (by decide)
  have hlo_v : (87255484 : ℝ) / (S : ℝ) ≤ (dLogLo 32768 30030 : ℝ) / (S : ℝ) := by
    have : (87255484 : ℝ) ≤ (dLogLo 32768 30030 : ℝ) := by
      exact_mod_cast (by decide : 87255484 ≤ dLogLo 32768 30030)
    gcongr
  have hhi_v : (dLogHi 32768 30030 : ℝ) / (S : ℝ) ≤ (87255550 : ℝ) / (S : ℝ) := by
    have : (dLogHi 32768 30030 : ℝ) ≤ (87255550 : ℝ) := by
      exact_mod_cast (by decide : dLogHi 32768 30030 ≤ 87255550)
    gcongr
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  norm_num [S] at hlo hhi hlo_v hhi_v ⊢
  constructor <;> linarith

-- ============================================================================
-- Section 3: Kernel Bitmask Sieve & SWAR Popcount with Soundness Proofs
-- ============================================================================

def firstHit (start p : ℕ) : ℕ :=
  let minVal := if 2 * start + 1 < p * p then p * p else 2 * start + 1
  let rem := minVal % p
  let hit := if rem == 0 then minVal else minVal + (p - rem)
  let oddHit := if hit % 2 == 0 then hit + p else hit
  (oddHit - (2 * start + 1)) / 2

def sievePrime (start W : ℕ) (mask : ℕ) (pp : ℕ × ℕ) : ℕ :=
  let p := pp.1
  let pat := pp.2
  let r := firstHit start p
  if r >= W then mask
  else mask ||| (pat <<< r)

def sieveBlock (start W full : ℕ) (primes : List (ℕ × ℕ)) : ℕ :=
  let comp := primes.foldl (sievePrime start W) 0
  full - (comp &&& full)

def swarMask (W step : ℕ) : ℕ :=
  let period := 2 * step
  let unit := (1 <<< step) - 1
  (((1 <<< W) - 1) / ((1 <<< period) - 1)) * unit

def mkSwarMasksGo : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, W, step, acc =>
    if step >= W then acc.reverse
    else mkSwarMasksGo fuel W (2 * step) ((step, swarMask W step) :: acc)

def mkSwarMasks (W : ℕ) : List (ℕ × ℕ) :=
  mkSwarMasksGo W W 1 []

def popcountMasks (masks : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  masks.foldl (fun acc sm => (acc &&& sm.2) + ((acc >>> sm.1) &&& sm.2)) x

def isSmallPrimeGo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else isSmallPrimeGo n fuel (d + 2)

def isSmallPrimeOdd (n : ℕ) : Bool :=
  if n < 3 then false else isSmallPrimeGo n n 3

def mkPat (W p : ℕ) : ℕ :=
  let m := W / p + 1
  ((1 <<< (p * m)) - 1) / ((1 <<< p) - 1)

def oddPrimeTableGo (W : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
    if k < 3 then acc
    else
      let acc' :=
        if isSmallPrimeOdd k then (k, mkPat W k) :: acc
        else acc
      oddPrimeTableGo W fuel (k - 2) acc'

def oddPrimeTable (N W : ℕ) : List (ℕ × ℕ) :=
  let k0 := if N % 2 == 0 then N - 1 else N
  oddPrimeTableGo W (k0 / 2 + 1) k0 []

private lemma one_shiftLeft_eq_two_pow (k : ℕ) : 1 <<< k = 2 ^ k := by
  simp [Nat.shiftLeft_eq]

private lemma geom_quot_succ (p m : ℕ) (hp : 0 < p) :
    (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
      ((2 ^ (p * m) - 1) / (2 ^ p - 1)) * 2 ^ p + 1 := by
  have hd : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne' 2
    omega
  have hstep : ∀ k : ℕ, 2 ^ (p * (k + 1)) - 1 = (2 ^ (p * k) - 1) * 2 ^ p + (2 ^ p - 1) := by
    intro k
    have ha : 1 ≤ 2 ^ (p * k) := Nat.one_le_pow _ _ (by decide)
    have hb : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    zify [ha, hb, show 1 ≤ 2 ^ (p * k) * 2 ^ p from Nat.mul_pos ha hb]
    ring
  have hdvd : (2 ^ p - 1) ∣ (2 ^ (p * m) - 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [hstep k]
      exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl
  obtain ⟨q, hq⟩ := hdvd
  rw [hstep m, hq]
  have h2 : (2 ^ p - 1) * q * 2 ^ p + (2 ^ p - 1) = (2 ^ p - 1) * (q * 2 ^ p + 1) := by ring
  rw [h2, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]

private lemma testBit_geom_quot (p m k : ℕ) (hp : 0 < p) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit k = decide (k < p * m ∧ k % p = 0) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [geom_quot_succ p m hp]
    set q := (2 ^ (p * m) - 1) / (2 ^ p - 1)
    have hmul : q * 2 ^ p + 1 = 1 ||| (q <<< p) := by
      rw [Nat.add_comm]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      cases i with
      | zero =>
        have hge0 : ¬ (p ≤ 0) := by omega
        simp only [Nat.testBit_zero, hge0, decide_false, Bool.false_and, Bool.or_false]
        have hp2 : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne'
        obtain ⟨c, hc⟩ := hp2
        rw [hc]
        have : (1 + q * (2 * c)) % 2 = 1 := by
          rw [show 1 + q * (2 * c) = 1 + 2 * (q * c) by ring]
          omega
        simp [this]
      | succ i =>
        rw [Nat.testBit_succ]
        have hdiv : (1 + q * 2 ^ p) / 2 = q * 2 ^ (p - 1) := by
          have hp2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
            cases p with
            | zero => omega
            | succ p' => simp [pow_succ, Nat.mul_comm]
          rw [hp2, show 1 + q * (2 * 2 ^ (p - 1)) = 1 + 2 * (q * 2 ^ (p - 1)) by ring]
          omega
        rw [hdiv]
        have h1 : (1 : ℕ).testBit (i + 1) = false := by simp [Nat.testBit_succ]
        simp only [h1, Bool.false_or]
        have hshift : q * 2 ^ (p - 1) = q <<< (p - 1) := by simp [Nat.shiftLeft_eq]
        rw [hshift, Nat.testBit_shiftLeft]
        by_cases hge : p ≤ i + 1
        · have hge' : p - 1 ≤ i := by omega
          simp [hge, hge', show i + 1 - p = i - (p - 1) by omega]
        · have hge' : ¬ (p - 1 ≤ i) := by omega
          simp [hge, hge']
    rw [hmul, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases k with
    | zero =>
      simp [Nat.mul_pos hp (Nat.succ_pos m)]
    | succ k' =>
      have h1 : (1 : ℕ).testBit (k' + 1) = false := by simp [Nat.testBit_succ]
      simp only [h1, Bool.false_or]
      by_cases hge : p ≤ k' + 1
      · simp only [hge, decide_true, Bool.true_and, ih (k' + 1 - p)]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨hlt, hmod⟩
          refine ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, ?_⟩
          have : k' + 1 = (k' + 1 - p) + p := by omega
          rw [this, Nat.add_mod_right]; exact hmod
        · rintro ⟨hlt, hmod⟩
          refine ⟨by rw [Nat.mul_add, Nat.mul_one] at hlt; omega, ?_⟩
          have : k' + 1 = (k' + 1 - p) + p := by omega
          rw [this, Nat.add_mod_right] at hmod; exact hmod
      · simp only [hge, decide_false, Bool.false_and]
        symm
        rw [decide_eq_false_iff_not]
        rintro ⟨_, hmod⟩
        have hlt : k' + 1 < p := by omega
        rw [Nat.mod_eq_of_lt hlt] at hmod
        omega

private lemma testBit_mkPat (W p k : ℕ) (hp : 0 < p) (hk : k < W) :
    (mkPat W p).testBit k = decide (k % p = 0) := by
  unfold mkPat
  dsimp only
  rw [one_shiftLeft_eq_two_pow, one_shiftLeft_eq_two_pow, testBit_geom_quot p (W / p + 1) k hp]
  have hlt : k < p * (W / p + 1) := by
    have := Nat.lt_mul_div_succ W hp
    omega
  simp [hlt]

private lemma testBit_mkPat_shiftLeft (W p r i : ℕ) (hp : 0 < p) (hi : i < W) :
    ((mkPat W p) <<< r).testBit i = true ↔
      ∃ j < (W - 1 - r) / p + 1, i = r + j * p := by
  rw [Nat.testBit_shiftLeft, testBit_mkPat W p (i - r) hp (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hr, hmod⟩
    refine ⟨(i - r) / p, ?_, ?_⟩
    · have hle : i - r ≤ W - 1 - r := by omega
      have hdiv := Nat.div_le_div_right (c := p) hle
      omega
    · have := Nat.div_add_mod (i - r) p
      rw [hmod, Nat.add_zero, Nat.mul_comm] at this
      omega
  · rintro ⟨j, _, rfl⟩
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_mod_left j p

private lemma firstHit_spec (start W p i : ℕ) (hp3 : 3 ≤ p) (hodd : Odd p) (hi : i < W) :
    (firstHit start p < W ∧
      ∃ j < (W - 1 - firstHit start p) / p + 1, i = firstHit start p + j * p) ↔
      (p ∣ 2 * (start + i) + 1 ∧ p * p ≤ 2 * (start + i) + 1) := by
  have hp0 : 0 < p := by omega
  have hpmod2 : p % 2 = 1 := by
    obtain ⟨k, rfl⟩ := hodd; omega
  set minVal := if 2 * start + 1 < p * p then p * p else 2 * start + 1
  set rem := minVal % p
  set hit := if rem == 0 then minVal else minVal + (p - rem)
  set oddHit := if hit % 2 == 0 then hit + p else hit
  have hhit_ge : minVal ≤ hit := by
    dsimp [hit]; split_ifs <;> omega
  have hhit_lt : hit < minVal + p := by
    dsimp [hit]; split_ifs with h
    · omega
    · have hrem : rem < p := Nat.mod_lt minVal hp0
      have hrem0 : rem ≠ 0 := by
        intro h0; exact h (by simp [h0])
      omega
  have hhit_dvd : p ∣ hit := by
    dsimp [hit]; split_ifs with h
    · exact Nat.dvd_of_mod_eq_zero (by simpa [rem] using h)
    · have hrem : rem < p := Nat.mod_lt minVal hp0
      have := Nat.div_add_mod minVal p
      refine ⟨minVal / p + 1, ?_⟩
      change p * (minVal / p) + rem = minVal at this
      have hmul : p * (minVal / p + 1) = p * (minVal / p) + p := by ring
      omega
  have hoddHit_ge : minVal ≤ oddHit := by
    dsimp [oddHit]; split_ifs <;> omega
  have hoddHit_dvd : p ∣ oddHit := by
    dsimp [oddHit]; split_ifs
    · exact dvd_add hhit_dvd dvd_rfl
    · exact hhit_dvd
  have hoddHit_odd : oddHit % 2 = 1 := by
    dsimp [oddHit]; split_ifs with h
    · have hh2 : hit % 2 = 0 := by simpa using h
      omega
    · have hh2 : hit % 2 ≠ 0 := by intro h0; exact h (by simp [h0])
      omega
  have hoddHit_le_start : 2 * start + 1 ≤ oddHit := by
    have : 2 * start + 1 ≤ minVal := by dsimp [minVal]; split_ifs <;> omega
    omega
  have hoddHit_le_pp : p * p ≤ oddHit := by
    have : p * p ≤ minVal := by dsimp [minVal]; split_ifs <;> omega
    omega
  have hoddHit_min : ∀ v : ℕ, minVal ≤ v → p ∣ v → v % 2 = 1 → oddHit ≤ v := by
    intro v hv hdv hvodd
    have hv_ge_hit : hit ≤ v := by
      by_contra hlt
      push Not at hlt
      obtain ⟨c1, hc1⟩ := hhit_dvd
      obtain ⟨c2, hc2⟩ := hdv
      have : p * c2 + p ≤ p * c1 := by
        have hlt' : c2 < c1 := by nlinarith
        nlinarith
      omega
    dsimp [oddHit]
    split_ifs with h
    · have hh2 : hit % 2 = 0 := by simpa using h
      have hne : hit ≠ v := by intro heq; rw [heq] at hh2; omega
      have hlt' : hit < v := lt_of_le_of_ne hv_ge_hit hne
      obtain ⟨c1, hc1⟩ := hhit_dvd
      obtain ⟨c2, hc2⟩ := hdv
      have : c1 + 1 ≤ c2 := by
        have : c1 < c2 := by nlinarith
        omega
      nlinarith
    · exact hv_ge_hit
  have hfh : firstHit start p = (oddHit - (2 * start + 1)) / 2 := rfl
  have hfh_eq : 2 * (start + firstHit start p) + 1 = oddHit := by
    rw [hfh]; omega
  constructor
  · rintro ⟨_, j, _, rfl⟩
    have hv : 2 * (start + (firstHit start p + j * p)) + 1 = oddHit + 2 * j * p := by
      calc 2 * (start + (firstHit start p + j * p)) + 1
          = (2 * (start + firstHit start p) + 1) + 2 * j * p := by ring
        _ = oddHit + 2 * j * p := by rw [hfh_eq]
    rw [hv]
    exact ⟨dvd_add hoddHit_dvd (dvd_mul_left p (2 * j)), Nat.le_add_right_of_le hoddHit_le_pp⟩
  · rintro ⟨hdvd, hpp⟩
    have hv_min : minVal ≤ 2 * (start + i) + 1 := by
      dsimp [minVal]; split_ifs <;> omega
    have hv_ge : oddHit ≤ 2 * (start + i) + 1 :=
      hoddHit_min _ hv_min hdvd (by omega)
    have hfh_le_i : firstHit start p ≤ i := by omega
    have hfh_lt : firstHit start p < W := lt_of_le_of_lt hfh_le_i hi
    have hdiff_dvd : p ∣ (2 * (start + i) + 1 - oddHit) :=
      Nat.dvd_sub hdvd hoddHit_dvd
    have hdiff_eq : 2 * (start + i) + 1 - oddHit = 2 * (i - firstHit start p) := by omega
    rw [hdiff_eq] at hdiff_dvd
    have hcop : Nat.Coprime p 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hidvd : p ∣ (i - firstHit start p) := hcop.dvd_of_dvd_mul_left hdiff_dvd
    obtain ⟨j, hj⟩ := hidvd
    refine ⟨hfh_lt, j, ?_, ?_⟩
    · have : j * p ≤ W - 1 - firstHit start p := by rw [Nat.mul_comm]; omega
      have := Nat.div_le_div_right (c := p) this
      rw [Nat.mul_div_cancel j hp0] at this
      omega
    · rw [Nat.mul_comm]; omega

private lemma testBit_sievePrime (start W mask : ℕ) (pd : ℕ × ℕ)
    (hpd : Nat.Prime pd.1 ∧ Odd pd.1 ∧ pd.2 = mkPat W pd.1)
    (i : ℕ) (hi : i < W) :
    (sievePrime start W mask pd).testBit i = true ↔
      mask.testBit i = true ∨ (pd.1 ∣ 2 * (start + i) + 1 ∧ pd.1 * pd.1 ≤ 2 * (start + i) + 1) := by
  obtain ⟨hp_prime, hp_odd, hp_pat⟩ := hpd
  have hp3 : 3 ≤ pd.1 := by
    have h2 := hp_prime.two_le
    obtain ⟨k, hk⟩ := hp_odd
    omega
  have hp0 : 0 < pd.1 := by omega
  unfold sievePrime
  dsimp only
  split_ifs with hge
  · constructor
    · intro h; exact Or.inl h
    · rintro (h | hdiv)
      · exact h
      · have := (firstHit_spec start W pd.1 i hp3 hp_odd hi).mpr hdiv
        omega
  · rw [hp_pat, Nat.testBit_or, Bool.or_eq_true, testBit_mkPat_shiftLeft W pd.1 _ i hp0 hi]
    constructor
    · rintro (h | ⟨j, hj, hji⟩)
      · exact Or.inl h
      · exact Or.inr ((firstHit_spec start W pd.1 i hp3 hp_odd hi).mp ⟨by omega, j, hj, hji⟩)
    · rintro (h | hdiv)
      · exact Or.inl h
      · obtain ⟨_, j, hj, hji⟩ := (firstHit_spec start W pd.1 i hp3 hp_odd hi).mpr hdiv
        exact Or.inr ⟨j, hj, hji⟩

private lemma testBit_foldl_sievePrime (start W : ℕ) (ps : List (ℕ × ℕ)) (init : ℕ)
    (hps : ∀ pd ∈ ps, Nat.Prime pd.1 ∧ Odd pd.1 ∧ pd.2 = mkPat W pd.1)
    (i : ℕ) (hi : i < W) :
    (ps.foldl (sievePrime start W) init).testBit i = true ↔
      init.testBit i = true ∨ ∃ pd ∈ ps, pd.1 ∣ 2 * (start + i) + 1 ∧ pd.1 * pd.1 ≤ 2 * (start + i) + 1 := by
  induction ps generalizing init with
  | nil => simp
  | cons pd rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (sievePrime start W init pd) (fun x hx => hps x (List.mem_cons_of_mem pd hx))]
    rw [testBit_sievePrime start W init pd (hps pd (List.mem_cons_self ..)) i hi]
    constructor
    · rintro ((h | h1) | ⟨q, hq, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨pd, Or.inl rfl, h1⟩
      · exact Or.inr ⟨q, Or.inr hq, h2⟩
    · rintro (h | ⟨q, rfl | hq, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨q, hq, h2⟩

private lemma testBit_two_pow_sub_one (W i : ℕ) :
    ((2 ^ W - 1 : ℕ)).testBit i = decide (i < W) := by
  have h : (2 ^ W - 1 : ℕ) = (2 ^ (1 * W) - 1) / (2 ^ 1 - 1) := by simp
  rw [h, testBit_geom_quot 1 W i (by decide)]
  simp [Nat.mod_one]

private lemma add_eq_or_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have h0 : a % 2 = 0 ∨ b % 2 = 0 := by
        have htb := congrArg (fun z => z.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at htb
        by_contra hboth
        have h1 : a % 2 = 1 := by omega
        have h2 : b % 2 = 1 := by omega
        simp [Nat.testBit_zero, h1, h2] at htb
      have hdiv : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have htb := congrArg (fun z => z.testBit (k + 1)) h
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at htb
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact htb
      have hrec : a / 2 + b / 2 = (a / 2) ||| (b / 2) :=
        ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) hdiv
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero =>
        simp only [Nat.testBit_or]
        rcases h0 with ha0 | hb0
        · have : (a + b) % 2 = b % 2 := by omega
          simp [Nat.testBit_zero, ha0, this]
        · have : (a + b) % 2 = a % 2 := by omega
          simp [Nat.testBit_zero, hb0, this]
      | succ k' =>
        have hsum_div : (a + b) / 2 = a / 2 + b / 2 := by
          rcases h0 with ha0 | hb0 <;> omega
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hsum_div, hrec,
          Nat.testBit_or]

private lemma testBit_sub_mask (W x i : ℕ) (hx : x ≤ 2 ^ W - 1) (hi : i < W) :
    ((2 ^ W - 1) - x).testBit i = !(x.testBit i) := by
  have hxlt : x < 2 ^ W := by
    have : 1 ≤ 2 ^ W := Nat.one_le_pow _ _ (by decide)
    omega
  have hfull : (2 ^ W - 1) - x = (2 ^ W - 1) ^^^ x := by
    have hadd : ((2 ^ W - 1) ^^^ x) + x = 2 ^ W - 1 := by
      have hdisj : (((2 ^ W - 1) ^^^ x) &&& x) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, testBit_two_pow_sub_one]
        by_cases hk : k < W
        · simp only [hk, decide_true]; cases x.testBit k <;> rfl
        · have hxf : x.testBit k = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hxf]
      rw [add_eq_or_of_and_eq_zero hdisj]
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_or, Nat.testBit_xor, testBit_two_pow_sub_one]
      by_cases hk : k < W
      · simp only [hk, decide_true]; cases x.testBit k <;> rfl
      · have hxf : x.testBit k = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hk, hxf]
    omega
  rw [hfull, Nat.testBit_xor, testBit_two_pow_sub_one, decide_eq_true hi]
  cases x.testBit i <;> rfl

private lemma testBit_sieveBlock (start W : ℕ) (ps : List (ℕ × ℕ))
    (h1 : ∀ pd ∈ ps, Nat.Prime pd.1 ∧ Odd pd.1 ∧ pd.2 = mkPat W pd.1)
    (h2 : ∀ q : ℕ, Nat.Prime q → Odd q → q * q ≤ 2 * (start + W) → ∃ d, (q, d) ∈ ps)
    (i : ℕ) (hi : i < W) (h3 : 1 ≤ start + i) :
    (sieveBlock start W ((1 <<< W) - 1) ps).testBit i = true ↔
      Nat.Prime (2 * (start + i) + 1) := by
  unfold sieveBlock
  rw [one_shiftLeft_eq_two_pow]
  set comp := ps.foldl (sievePrime start W) 0
  have hle : comp &&& (2 ^ W - 1) ≤ 2 ^ W - 1 := Nat.and_le_right
  rw [testBit_sub_mask W (comp &&& (2 ^ W - 1)) i hle hi, Bool.not_eq_true',
    Nat.testBit_and, testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true,
    Bool.eq_false_iff, ne_eq, testBit_foldl_sievePrime start W ps 0 h1 i hi]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  set n := 2 * (start + i) + 1
  have hn3 : 3 ≤ n := by omega
  constructor
  · intro hno
    rw [Nat.prime_def]
    refine ⟨by omega, ?_⟩
    intro m hm
    by_contra hne
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
    have hm1 : 1 < m := by have : m ≠ 1 := fun h => hne (Or.inl h); omega
    have hmn : m < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hm) (fun h => hne (Or.inr h))
    let q := min m (n / m)
    have hq_ge2 : 2 ≤ q := by
      dsimp [q]
      have hdiv_gt1 : 1 < n / m := by
        obtain ⟨c, hc⟩ := hm
        have : n / m = c := by rw [hc, Nat.mul_div_cancel_left c (by omega)]
        rw [this]
        rcases eq_or_lt_of_le (show 1 ≤ c by nlinarith) with rfl | hgt
        · rw [Nat.mul_one] at hc; omega
        · exact hgt
      exact le_min (by omega) (by omega)
    have hq_sq : q * q ≤ n := by
      dsimp [q]
      rcases le_total m (n / m) with hle' | hle'
      · rw [min_eq_left hle']
        calc m * m ≤ m * (n / m) := Nat.mul_le_mul_left m hle'
          _ = n := Nat.mul_div_cancel' hm
      · rw [min_eq_right hle']
        calc (n / m) * (n / m) ≤ (n / m) * m := Nat.mul_le_mul_left _ hle'
          _ = n := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hm
    have hq_dvd : q ∣ n := by
      dsimp [q]
      rcases le_total m (n / m) with hle' | hle'
      · rw [min_eq_left hle']; exact hm
      · rw [min_eq_right hle']; exact Nat.div_dvd_of_dvd hm
    let p := q.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := dvd_trans (Nat.minFac_dvd q) hq_dvd
    have hp_odd : Odd p := by
      rcases Nat.even_or_odd p with ⟨k, hk⟩ | hodd
      · have h2dvd : 2 ∣ n := dvd_trans ⟨k, by omega⟩ hp_dvd
        omega
      · exact hodd
    have hp_le_q : p ≤ q := Nat.minFac_le (by omega)
    have hp_sq : p * p ≤ n := le_trans (Nat.mul_le_mul hp_le_q hp_le_q) hq_sq
    have hp_sq_W : p * p ≤ 2 * (start + W) := by omega
    obtain ⟨d, hd⟩ := h2 p hp_prime hp_odd hp_sq_W
    exact hno ⟨(p, d), hd, hp_dvd, hp_sq⟩
  · intro hn_prime
    rintro ⟨pd, hmem, hdvd, hsq⟩
    obtain ⟨hp_prime, _, _⟩ := h1 pd hmem
    rcases hn_prime.eq_one_or_self_of_dvd pd.1 hdvd with h1' | hself
    · exact hp_prime.ne_one h1'
    · have : 2 ≤ pd.1 := hp_prime.two_le
      nlinarith

private lemma isSmallPrimeGo_iff (n fuel d : ℕ) (hn : 3 ≤ n) (hn_odd : Odd n)
    (hd : 3 ≤ d) (hd_odd : Odd d) (hfuel : n ≤ fuel + d)
    (hprev : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) :
    isSmallPrimeGo n fuel d = true ↔ Nat.Prime n := by
  induction fuel generalizing d with
  | zero =>
    simp only [isSmallPrimeGo, true_iff]
    rw [Nat.prime_def]
    refine ⟨by omega, ?_⟩
    intro m hm
    by_contra hne
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
    have hm2 : 2 ≤ m := by have : m ≠ 1 := fun h => hne (Or.inl h); omega
    have hmn : m < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hm) (fun h => hne (Or.inr h))
    exact hprev m hm2 (by omega) hm
  | succ fuel ih =>
    unfold isSmallPrimeGo
    split_ifs with hgt hdiv
    · simp only [true_iff]
      rw [Nat.prime_def]
      refine ⟨by omega, ?_⟩
      intro m hm
      by_contra hne
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
      have hm2 : 2 ≤ m := by have : m ≠ 1 := fun h => hne (Or.inl h); omega
      have hmn : m < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hm) (fun h => hne (Or.inr h))
      let q := min m (n / m)
      have hq2 : 2 ≤ q := by
        dsimp [q]
        obtain ⟨c, hc⟩ := hm
        have hdivc : n / m = c := by rw [hc, Nat.mul_div_cancel_left c (by omega)]
        rw [hdivc]
        rcases eq_or_lt_of_le (show 1 ≤ c by nlinarith) with rfl | hgt'
        · rw [Nat.mul_one] at hc; omega
        · exact le_min hm2 (by omega)
      have hq_sq : q * q ≤ n := by
        dsimp [q]
        rcases le_total m (n / m) with hle' | hle'
        · rw [min_eq_left hle']
          calc m * m ≤ m * (n / m) := Nat.mul_le_mul_left m hle'
            _ = n := Nat.mul_div_cancel' hm
        · rw [min_eq_right hle']
          calc (n / m) * (n / m) ≤ (n / m) * m := Nat.mul_le_mul_left _ hle'
            _ = n := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hm
      have hq_lt_d : q < d := by nlinarith
      have hq_dvd : q ∣ n := by
        dsimp [q]
        rcases le_total m (n / m) with hle' | hle'
        · rw [min_eq_left hle']; exact hm
        · rw [min_eq_right hle']; exact Nat.div_dvd_of_dvd hm
      exact hprev q hq2 hq_lt_d hq_dvd
    · simp only [false_iff]
      intro hpr
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hdiv)
      rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hself
      · omega
      · nlinarith
    · have hd2_odd : Odd (d + 2) := by
        obtain ⟨t, rfl⟩ := hd_odd
        exact ⟨t + 1, by omega⟩
      apply ih (d + 2) (by omega) hd2_odd (by omega)
      intro k hk2 hkd
      rcases lt_or_ge k d with hlt | hge
      · exact hprev k hk2 hlt
      · rcases eq_or_lt_of_le hge with rfl | hgt'
        · intro hdvd
          have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hdiv (by simp [hmod])
        · have hk_eq : k = d + 1 := by omega
          subst hk_eq
          intro hdvd
          obtain ⟨t, rfl⟩ := hd_odd
          have h2dvd : 2 ∣ (2 * t + 1 + 1) := ⟨t + 1, by omega⟩
          have h2n : 2 ∣ n := dvd_trans h2dvd hdvd
          obtain ⟨m, rfl⟩ := hn_odd
          omega

private lemma isSmallPrimeOdd_iff (n : ℕ) (hn_odd : Odd n) :
    isSmallPrimeOdd n = true ↔ Nat.Prime n := by
  unfold isSmallPrimeOdd
  split_ifs with h
  · simp only [false_iff]
    intro hp
    have := hp.two_le
    obtain ⟨m, rfl⟩ := hn_odd
    omega
  · apply isSmallPrimeGo_iff n n 3 (by omega) hn_odd le_rfl ⟨1, rfl⟩ (by omega)
    intro k hk2 hk3 hdvd
    have hk_eq : k = 2 := by omega
    subst hk_eq
    obtain ⟨m, rfl⟩ := hn_odd
    omega

private lemma oddPrimeTableGo_spec (W fuel k : ℕ) (hk_odd : Odd k ∨ k = 1) (hfuel : k ≤ 2 * fuel + 1)
    (acc : List (ℕ × ℕ)) :
    (∀ pd ∈ oddPrimeTableGo W fuel k acc,
      (pd ∈ acc) ∨ (Nat.Prime pd.1 ∧ Odd pd.1 ∧ pd.2 = mkPat W pd.1)) ∧
    (∀ q, Nat.Prime q → Odd q → q ≤ k → ∃ d, (q, d) ∈ oddPrimeTableGo W fuel k acc) ∧
    (∀ pd ∈ acc, pd ∈ oddPrimeTableGo W fuel k acc) := by
  induction fuel generalizing k acc with
  | zero =>
    simp only [oddPrimeTableGo]
    refine ⟨fun pd h => Or.inl h, ?_, fun pd h => h⟩
    intro q hq _ hqk
    have := hq.two_le; omega
  | succ fuel ih =>
    unfold oddPrimeTableGo
    by_cases hlt : k < 3
    · simp only [hlt, ↓reduceIte]
      refine ⟨fun pd h => Or.inl h, ?_, fun pd h => h⟩
      intro q hq hqodd hqk
      have := hq.two_le
      obtain ⟨m, rfl⟩ := hqodd
      omega
    · simp only [hlt, ↓reduceIte]
      have hk_odd' : Odd k := by
        rcases hk_odd with h | rfl
        · exact h
        · omega
      have hk2_odd : Odd (k - 2) ∨ k - 2 = 1 := by
        obtain ⟨m, rfl⟩ := hk_odd'
        rcases m with _ | _ | m'
        · omega
        · right; omega
        · left; exact ⟨m' + 1, by omega⟩
      let acc' := if isSmallPrimeOdd k = true then (k, mkPat W k) :: acc else acc
      change (∀ pd ∈ oddPrimeTableGo W fuel (k - 2) acc', _) ∧
        (∀ q, Nat.Prime q → Odd q → q ≤ k → ∃ d, (q, d) ∈ oddPrimeTableGo W fuel (k - 2) acc') ∧
        (∀ pd ∈ acc, pd ∈ oddPrimeTableGo W fuel (k - 2) acc')
      obtain ⟨hA, hB, hC⟩ := ih (k - 2) hk2_odd (by omega) acc'
      refine ⟨?_, ?_, ?_⟩
      · intro pd hpd
        rcases hA pd hpd with hacc' | hpr
        · dsimp [acc'] at hacc'
          by_cases hsp : isSmallPrimeOdd k = true
          · simp only [hsp, ↓reduceIte] at hacc'
            rcases List.mem_cons.mp hacc' with rfl | hmem
            · right
              exact ⟨(isSmallPrimeOdd_iff k hk_odd').mp hsp, hk_odd', rfl⟩
            · exact Or.inl hmem
          · simp only [hsp] at hacc'
            exact Or.inl hacc'
        · exact Or.inr hpr
      · intro q hq hqodd hqk
        rcases eq_or_lt_of_le hqk with rfl | hqlt
        · have hsp : isSmallPrimeOdd q = true := (isSmallPrimeOdd_iff q hqodd).mpr hq
          refine ⟨mkPat W q, hC (q, mkPat W q) ?_⟩
          dsimp [acc']
          simp only [hsp, ↓reduceIte]
          exact List.mem_cons_self ..
        · have hqle : q ≤ k - 2 := by
            obtain ⟨m1, rfl⟩ := hqodd
            obtain ⟨m2, rfl⟩ := hk_odd'
            omega
          exact hB q hq hqodd hqle
      · intro pd hpd
        apply hC
        dsimp [acc']
        by_cases hsp : isSmallPrimeOdd k = true
        · simp only [hsp, ↓reduceIte]
          exact List.mem_cons_of_mem _ hpd
        · simp only [hsp]
          exact hpd

private lemma oddPrimeTable_spec (N W : ℕ) (hN : 3 ≤ N) :
    (∀ pd ∈ oddPrimeTable N W,
      Nat.Prime pd.1 ∧ Odd pd.1 ∧ pd.2 = mkPat W pd.1) ∧
    (∀ q, Nat.Prime q → Odd q → q ≤ N → ∃ d, (q, d) ∈ oddPrimeTable N W) := by
  unfold oddPrimeTable
  dsimp only
  set k0 := if N % 2 == 0 then N - 1 else N
  have hk0_odd : Odd k0 := by
    dsimp [k0]; split_ifs with h
    · have : N % 2 = 0 := by simpa using h
      exact ⟨(N - 2) / 2, by omega⟩
    · have : N % 2 ≠ 0 := by intro h0; exact h (by simp [h0])
      exact ⟨N / 2, by omega⟩
  obtain ⟨hA, hB, _⟩ := oddPrimeTableGo_spec W (k0 / 2 + 1) k0 (Or.inl hk0_odd) (by omega) []
  refine ⟨fun pd h => (hA pd h).resolve_left (by simp), ?_⟩
  intro q hq hqodd hqN
  have hqk0 : q ≤ k0 := by
    dsimp [k0]; split_ifs with h
    · have hN2 : N % 2 = 0 := by simpa using h
      obtain ⟨m, rfl⟩ := hqodd
      omega
    · exact hqN
  exact hB q hq hqodd hqk0

-- SWAR Popcount Soundness
private def bitCount (W x : ℕ) : ℕ :=
  ((Finset.range W).filter (fun i => x.testBit i)).card

private def lane (s x l : ℕ) : ℕ :=
  (x / 2 ^ (l * s)) % (2 ^ s)

private lemma testBit_swarMask (W s i : ℕ) (hs : 0 < s) (hdvd : (2 * s) ∣ W) :
    (swarMask W s).testBit i = decide (i < W ∧ Even (i / s)) := by
  unfold swarMask
  dsimp only
  rw [one_shiftLeft_eq_two_pow, one_shiftLeft_eq_two_pow, one_shiftLeft_eq_two_pow]
  obtain ⟨m, rfl⟩ := hdvd
  set Q := (2 ^ (2 * s * m) - 1) / (2 ^ (2 * s) - 1)
  have hQ_eq : Q * (2 ^ s - 1) = ∑ j ∈ Finset.range m, (2 ^ s - 1) * 2 ^ (j * (2 * s)) := by
    clear i
    induction m with
    | zero => simp [Q]
    | succ m' ih =>
      have hqsucc := geom_quot_succ (2 * s) m' (by omega)
      dsimp [Q] at ih ⊢
      rw [hqsucc, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm, ih, Finset.sum_mul,
        Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        rw [Nat.mul_assoc, ← pow_add]
        congr 2; ring
      · simp
  have htest_sum : ∀ (M : ℕ) (k : ℕ),
      (∑ j ∈ Finset.range M, (2 ^ s - 1) * 2 ^ (j * (2 * s))).testBit k =
        decide (k < 2 * s * M ∧ k % (2 * s) < s) := by
    intro M
    induction M with
    | zero => simp
    | succ M' ih =>
      intro k
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_mul, pow_zero, Nat.mul_one]
      set rest := ∑ j ∈ Finset.range M', (2 ^ s - 1) * 2 ^ ((j + 1) * (2 * s))
      have hrest : rest = (∑ j ∈ Finset.range M', (2 ^ s - 1) * 2 ^ (j * (2 * s))) * 2 ^ (2 * s) := by
        dsimp [rest]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.mul_assoc, ← pow_add]
        congr 2; ring
      rw [Nat.add_comm, hrest]
      set R := ∑ j ∈ Finset.range M', (2 ^ s - 1) * 2 ^ (j * (2 * s))
      have hdisj : (2 ^ s - 1) + R * 2 ^ (2 * s) = (2 ^ s - 1) ||| (R <<< (2 * s)) := by
        rw [Nat.shiftLeft_eq]
        have hand : ((2 ^ s - 1) &&& (R * 2 ^ (2 * s))) = 0 := by
          apply Nat.eq_of_testBit_eq; intro r
          rw [Nat.testBit_and, Nat.zero_testBit, testBit_two_pow_sub_one]
          have hsh : (R * 2 ^ (2 * s)).testBit r = (decide (2 * s ≤ r) && R.testBit (r - 2 * s)) := by
            rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          rw [hsh]
          by_cases hr : r < s
          · have : ¬ (2 * s ≤ r) := by omega
            simp [hr, this]
          · simp [hr]
        exact add_eq_or_of_and_eq_zero hand
      rw [hdisj, Nat.testBit_or, testBit_two_pow_sub_one, Nat.testBit_shiftLeft, ih]
      by_cases hlt : k < 2 * s
      · have hge : ¬ (2 * s ≤ k) := by omega
        simp only [hge, decide_false, Bool.false_and, Bool.or_false]
        rw [Nat.mod_eq_of_lt hlt]
        apply decide_eq_decide.mpr
        constructor
        · intro hks; exact ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, hks⟩
        · exact And.right
      · have hks : ¬ (k < s) := by omega
        have hge : 2 * s ≤ k := by omega
        simp only [hks, hge, decide_false, decide_true, Bool.false_or, Bool.true_and]
        apply decide_eq_decide.mpr
        have hmod : (k - 2 * s) % (2 * s) = k % (2 * s) := by
          have : k = (k - 2 * s) + 2 * s := by omega
          conv_rhs => rw [this, Nat.add_mod_right]
        rw [hmod]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by rw [Nat.mul_add, Nat.mul_one] at h1; omega, h2⟩
  rw [hQ_eq, htest_sum m i]
  apply decide_eq_decide.mpr
  have hev : Even (i / s) ↔ i % (2 * s) < s := by
    have hdiv := Nat.div_add_mod i (2 * s)
    set q := i / (2 * s)
    set r := i % (2 * s)
    have hr : r < 2 * s := Nat.mod_lt i (by omega)
    have hq_eq : i / s = 2 * q + r / s := by
      have : i = s * (2 * q) + r := by linarith
      rw [this, Nat.mul_add_div hs]
    rw [hq_eq]
    constructor
    · rintro ⟨t, ht⟩
      have hrs : r / s < 2 := (Nat.div_lt_iff_lt_mul hs).mpr (by linarith)
      have hr0 : r / s = 0 := by generalize r / s = u at hrs ht ⊢; omega
      exact (Nat.div_eq_zero_iff_lt hs).mp hr0
    · intro hrs
      have hr0 : r / s = 0 := Nat.div_eq_of_lt hrs
      rw [hr0, Nat.add_zero]
      exact ⟨q, by ring⟩
  rw [hev]

private lemma sum_lanes_eq {s m x : ℕ} (hx : x < 2 ^ (m * s)) :
    ∑ l ∈ Finset.range m, lane s x l * 2 ^ (l * s) = x := by
  induction m generalizing x with
  | zero =>
    simp at hx
    simp [hx]
  | succ m' ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mul, pow_zero, Nat.mul_one]
    have hq : x / 2 ^ s < 2 ^ (m' * s) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add, show m' * s + s = (m' + 1) * s by ring]
      exact hx
    have hlane_shift : ∀ l : ℕ, lane s x (l + 1) = lane s (x / 2 ^ s) l := by
      intro l
      simp only [lane, Nat.div_div_eq_div_mul, ← pow_add, show s + l * s = (l + 1) * s by ring]
    have hsum : ∑ l ∈ Finset.range m', lane s x (l + 1) * 2 ^ ((l + 1) * s) =
        (∑ l ∈ Finset.range m', lane s (x / 2 ^ s) l * 2 ^ (l * s)) * 2 ^ s := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [hlane_shift l, Nat.mul_assoc, ← pow_add, show l * s + s = (l + 1) * s by ring]
    rw [hsum, ih hq]
    simp only [lane, Nat.zero_mul, pow_zero, Nat.div_one]
    have := Nat.div_add_mod x (2 ^ s)
    linarith

private lemma lane_of_sum {B m : ℕ} (hB : 0 < B) (d : ℕ → ℕ) (hd : ∀ l < m, d l < B)
    (l : ℕ) (hl : l < m) :
    ((∑ j ∈ Finset.range m, d j * B ^ j) / B ^ l) % B = d l := by
  induction m generalizing l d with
  | zero => omega
  | succ m' ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.mul_one]
    have hshift : ∑ j ∈ Finset.range m', d (j + 1) * B ^ (j + 1) =
        (∑ j ∈ Finset.range m', d (j + 1) * B ^ j) * B := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ, Nat.mul_assoc]
    rw [hshift]
    cases l with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (hd 0 (Nat.succ_pos m'))
    | succ l' =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv1 : ((∑ j ∈ Finset.range m', d (j + 1) * B ^ j) * B + d 0) / B =
          ∑ j ∈ Finset.range m', d (j + 1) * B ^ j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB,
          Nat.div_eq_of_lt (hd 0 (Nat.succ_pos m')), Nat.zero_add]
      rw [hdiv1]
      exact ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega)) l' (by omega)

private lemma sum_digits_lt {B m : ℕ} (d : ℕ → ℕ) (hd : ∀ l < m, d l < B) :
    ∑ j ∈ Finset.range m, d j * B ^ j < B ^ m := by
  induction m generalizing d with
  | zero => simp
  | succ m' ih =>
    rw [Finset.sum_range_succ', pow_zero, Nat.mul_one]
    have hshift : ∑ j ∈ Finset.range m', d (j + 1) * B ^ (j + 1) =
        (∑ j ∈ Finset.range m', d (j + 1) * B ^ j) * B := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _; rw [pow_succ, Nat.mul_assoc]
    rw [hshift, pow_succ]
    have h1 := ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega))
    have h0 := hd 0 (Nat.succ_pos m')
    have h2 : (∑ j ∈ Finset.range m', d (j + 1) * B ^ j + 1) * B ≤ B ^ m' * B :=
      Nat.mul_le_mul_right B h1
    linarith

private lemma swar_step_spec {W s m x : ℕ} (hs : 0 < s) (hW : W = 2 * s * m)
    (hx : x < 2 ^ W) (hbound : ∀ l < 2 * m, lane s x l ≤ s) :
    let next := (x &&& swarMask W s) + ((x >>> s) &&& swarMask W s)
    next < 2 ^ W ∧
    (∀ l < m, lane (2 * s) next l = lane s x (2 * l) + lane s x (2 * l + 1)) ∧
    (∀ l < m, lane (2 * s) next l ≤ 2 * s) ∧
    (∑ l ∈ Finset.range m, lane (2 * s) next l = ∑ l ∈ Finset.range (2 * m), lane s x l) := by
  intro next
  have hdvd : (2 * s) ∣ W := ⟨m, hW⟩
  have hM : ∀ i, (swarMask W s).testBit i = decide (i < W ∧ Even (i / s)) :=
    fun i => testBit_swarMask W s i hs hdvd
  have hWpow : 2 ^ W = (2 ^ (2 * s)) ^ m := by rw [hW, pow_mul]
  have h1_eq : x &&& swarMask W s = ∑ l ∈ Finset.range m, lane s x (2 * l) * (2 ^ (2 * s)) ^ l := by
    have hlt1 : x &&& swarMask W s < 2 ^ W := by
      have : x &&& swarMask W s ≤ x := Nat.and_le_left
      omega
    have hlt2 : ∑ l ∈ Finset.range m, lane s x (2 * l) * (2 ^ (2 * s)) ^ l < 2 ^ W := by
      rw [hWpow]
      apply sum_digits_lt
      intro l _
      exact lt_trans (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by decide) (by omega))
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < W
    · rw [Nat.testBit_and, hM i]
      simp only [hi, true_and]
      have hl_lt : i / (2 * s) < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm, ← hW]; exact hi)
      set l := i / (2 * s)
      set r := i % (2 * s)
      have hir : i = l * (2 * s) + r := by
        have := Nat.div_add_mod i (2 * s)
        dsimp [l, r]; linarith
      have hr : r < 2 * s := Nat.mod_lt i (by omega)
      have hsum_digit : ((∑ j ∈ Finset.range m, lane s x (2 * j) * (2 ^ (2 * s)) ^ j) / (2 ^ (2 * s)) ^ l) %
          (2 ^ (2 * s)) = lane s x (2 * l) :=
        lane_of_sum (by positivity) (fun j => lane s x (2 * j))
          (fun j _ => lt_trans (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by decide) (by omega))) l hl_lt
      have htb_rhs : (∑ j ∈ Finset.range m, lane s x (2 * j) * (2 ^ (2 * s)) ^ j).testBit i =
          (lane s x (2 * l)).testBit r := by
        rw [hir, ← hsum_digit, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
          ← pow_mul, Nat.testBit_div_two_pow, Nat.mul_comm (2 * s) l, Nat.add_comm]
      rw [htb_rhs]
      by_cases hrs : r < s
      · have hev : Even (i / s) := by
          have : i / s = 2 * l := by
            rw [hir, show l * (2 * s) = s * (2 * l) by ring, Nat.mul_add_div hs,
              Nat.div_eq_of_lt hrs, Nat.add_zero]
          rw [this]; exact ⟨l, by ring⟩
        simp only [hev, decide_true, Bool.and_true]
        simp only [lane, Nat.testBit_mod_two_pow, decide_eq_true hrs, Bool.true_and,
          Nat.testBit_div_two_pow]
        rw [hir]; congr 1; ring
      · have hnot : ¬ Even (i / s) := by
          have : i / s = 2 * l + 1 := by
            have hr1 : r / s = 1 := by
              have : 1 ≤ r / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
              have : r / s < 2 := (Nat.div_lt_iff_lt_mul hs).mpr (by linarith)
              omega
            rw [hir, show l * (2 * s) = s * (2 * l) by ring, Nat.mul_add_div hs, hr1]
          rw [this]; rintro ⟨t, ht⟩; omega
        simp only [hnot, decide_false, Bool.and_false]
        symm
        apply Nat.testBit_eq_false_of_lt
        exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by omega))
    · have h1 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega : W ≤ i)))
      have h2 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega : W ≤ i)))
      rw [h1, h2]
  have h2_eq : (x >>> s) &&& swarMask W s = ∑ l ∈ Finset.range m, lane s x (2 * l + 1) * (2 ^ (2 * s)) ^ l := by
    have hlt1 : (x >>> s) &&& swarMask W s < 2 ^ W := by
      have : (x >>> s) &&& swarMask W s ≤ x >>> s := Nat.and_le_left
      have : x >>> s ≤ x := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self x _
      omega
    have hlt2 : ∑ l ∈ Finset.range m, lane s x (2 * l + 1) * (2 ^ (2 * s)) ^ l < 2 ^ W := by
      rw [hWpow]
      apply sum_digits_lt
      intro l _
      exact lt_trans (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by decide) (by omega))
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < W
    · rw [Nat.testBit_and, hM i, Nat.testBit_shiftRight]
      simp only [hi, true_and]
      have hl_lt : i / (2 * s) < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm, ← hW]; exact hi)
      set l := i / (2 * s)
      set r := i % (2 * s)
      have hir : i = l * (2 * s) + r := by
        have := Nat.div_add_mod i (2 * s)
        dsimp [l, r]; linarith
      have hr : r < 2 * s := Nat.mod_lt i (by omega)
      have hsum_digit : ((∑ j ∈ Finset.range m, lane s x (2 * j + 1) * (2 ^ (2 * s)) ^ j) / (2 ^ (2 * s)) ^ l) %
          (2 ^ (2 * s)) = lane s x (2 * l + 1) :=
        lane_of_sum (by positivity) (fun j => lane s x (2 * j + 1))
          (fun j _ => lt_trans (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by decide) (by omega))) l hl_lt
      have htb_rhs : (∑ j ∈ Finset.range m, lane s x (2 * j + 1) * (2 ^ (2 * s)) ^ j).testBit i =
          (lane s x (2 * l + 1)).testBit r := by
        rw [hir, ← hsum_digit, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
          ← pow_mul, Nat.testBit_div_two_pow, Nat.mul_comm (2 * s) l, Nat.add_comm]
      rw [htb_rhs]
      by_cases hrs : r < s
      · have hev : Even (i / s) := by
          have : i / s = 2 * l := by
            rw [hir, show l * (2 * s) = s * (2 * l) by ring, Nat.mul_add_div hs,
              Nat.div_eq_of_lt hrs, Nat.add_zero]
          rw [this]; exact ⟨l, by ring⟩
        simp only [hev, decide_true, Bool.and_true]
        simp only [lane, Nat.testBit_mod_two_pow, decide_eq_true hrs, Bool.true_and,
          Nat.testBit_div_two_pow]
        rw [hir]; congr 1; ring
      · have hnot : ¬ Even (i / s) := by
          have : i / s = 2 * l + 1 := by
            have hr1 : r / s = 1 := by
              have : 1 ≤ r / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
              have : r / s < 2 := (Nat.div_lt_iff_lt_mul hs).mpr (by linarith)
              omega
            rw [hir, show l * (2 * s) = s * (2 * l) by ring, Nat.mul_add_div hs, hr1]
          rw [this]; rintro ⟨t, ht⟩; omega
        simp only [hnot, decide_false, Bool.and_false]
        symm
        apply Nat.testBit_eq_false_of_lt
        exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by omega))
    · have h1 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega : W ≤ i)))
      have h2 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega : W ≤ i)))
      rw [h1, h2]
  have hnext_eq : next = ∑ l ∈ Finset.range m, (lane s x (2 * l) + lane s x (2 * l + 1)) * (2 ^ (2 * s)) ^ l := by
    dsimp [next]
    rw [h1_eq, h2_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _; ring
  have h2s_lt : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
  have hdl : ∀ l < m, lane s x (2 * l) + lane s x (2 * l + 1) < 2 ^ (2 * s) := by
    intro l hl
    have h1 := hbound (2 * l) (by omega)
    have h2 := hbound (2 * l + 1) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnext_eq, hWpow]
    exact sum_digits_lt _ hdl
  · intro l hl
    rw [hnext_eq]
    unfold lane
    rw [show 2 ^ (l * (2 * s)) = (2 ^ (2 * s)) ^ l by rw [← pow_mul, Nat.mul_comm]]
    exact lane_of_sum (by positivity) _ hdl l hl
  · intro l hl
    have h1 := hbound (2 * l) (by omega)
    have h2 := hbound (2 * l + 1) (by omega)
    have hle_eq : lane (2 * s) next l = lane s x (2 * l) + lane s x (2 * l + 1) := by
      rw [hnext_eq]; unfold lane
      rw [show 2 ^ (l * (2 * s)) = (2 ^ (2 * s)) ^ l by rw [← pow_mul, Nat.mul_comm]]
      exact lane_of_sum (by positivity) _ hdl l hl
    omega
  · have heq_sum : ∑ l ∈ Finset.range m, lane (2 * s) next l =
        ∑ l ∈ Finset.range m, (lane s x (2 * l) + lane s x (2 * l + 1)) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [hnext_eq]; unfold lane
      rw [show 2 ^ (l * (2 * s)) = (2 ^ (2 * s)) ^ l by rw [← pow_mul, Nat.mul_comm]]
      exact lane_of_sum (by positivity) _ hdl l (Finset.mem_range.mp hl)
    rw [heq_sum]
    clear heq_sum hnext_eq h1_eq h2_eq hdl hbound hx hW hdvd hM next hWpow
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (m' + 1) = 2 * m' + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring

private lemma mkSwarMasksGo_eq (fuel k j : ℕ) (hj : j ≤ k) (hfuel : k - j ≤ fuel) (acc : List (ℕ × ℕ)) :
    mkSwarMasksGo fuel (2 ^ k) (2 ^ j) acc =
      acc.reverse ++ (List.range (k - j)).map (fun i => (2 ^ (j + i), swarMask (2 ^ k) (2 ^ (j + i)))) := by
  induction fuel generalizing j acc with
  | zero =>
    have hjk : j = k := by omega
    subst hjk
    simp [mkSwarMasksGo]
  | succ fuel ih =>
    unfold mkSwarMasksGo
    split_ifs with hge
    · have hjk : j = k := by
        have : k ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hge
        omega
      subst hjk
      simp
    · have hlt : j < k := by
        have : ¬ (k ≤ j) := fun h => hge (Nat.pow_le_pow_right (by decide) h)
        omega
      have hpow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]
      rw [hpow, ih (j + 1) (by omega) (by omega) ((2 ^ j, swarMask (2 ^ k) (2 ^ j)) :: acc)]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      rw [show k - j = (k - (j + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [Nat.add_assoc, Nat.add_comm 1 i]

private lemma popcountMasks_eq_bitCount (k x : ℕ) (hx : x < 2 ^ (2 ^ k)) :
    popcountMasks (mkSwarMasks (2 ^ k)) x = bitCount (2 ^ k) x := by
  have hmasks : mkSwarMasks (2 ^ k) =
      (List.range k).map (fun i => (2 ^ i, swarMask (2 ^ k) (2 ^ i))) := by
    unfold mkSwarMasks
    simpa using mkSwarMasksGo_eq (2 ^ k) k 0 (Nat.zero_le k) (by have := Nat.lt_two_pow_self (n := k); omega) []
  unfold popcountMasks
  rw [hmasks]
  suffices hgen : ∀ r ≤ k,
      let y := ((List.range r).map (fun i => (2 ^ i, swarMask (2 ^ k) (2 ^ i)))).foldl
        (fun acc sm => (acc &&& sm.2) + ((acc >>> sm.1) &&& sm.2)) x
      y < 2 ^ (2 ^ k) ∧
      (∀ l < 2 ^ (k - r), lane (2 ^ r) y l ≤ 2 ^ r) ∧
      (∑ l ∈ Finset.range (2 ^ (k - r)), lane (2 ^ r) y l = bitCount (2 ^ k) x) by
    set y := ((List.range k).map (fun i => (2 ^ i, swarMask (2 ^ k) (2 ^ i)))).foldl
      (fun acc sm => (acc &&& sm.2) + ((acc >>> sm.1) &&& sm.2)) x
    obtain ⟨hlt, _, hsum⟩ := hgen k le_rfl
    have hlt' : y < 2 ^ (2 ^ k) := hlt
    simp only [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton] at hsum
    have hlane0 : lane (2 ^ k) y 0 = y := by
      unfold lane
      simp only [Nat.zero_mul, pow_zero, Nat.div_one]
      exact Nat.mod_eq_of_lt hlt'
    rw [← hsum]
    exact hlane0.symm
  intro r hr
  induction r with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.foldl_nil, Nat.sub_zero, pow_zero]
    refine ⟨hx, ?_, ?_⟩
    · intro l _
      unfold lane
      simp only [Nat.mul_one, pow_one]
      have : (x / 2 ^ l) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    · unfold bitCount
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro l _
      unfold lane
      rw [Nat.mul_one, pow_one, Nat.testBit_eq_decide_div_mod_eq]
      have : (x / 2 ^ l) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h1 : (x / 2 ^ l) % 2 = 1
      · simp [h1]
      · have h0 : (x / 2 ^ l) % 2 = 0 := by omega
        simp [h0]
  | succ r' ih =>
    obtain ⟨hy_lt, hy_b, hy_sum⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    have hW : 2 ^ k = 2 * 2 ^ r' * 2 ^ (k - (r' + 1)) := by
      rw [show 2 * 2 ^ r' = 2 ^ (r' + 1) by rw [pow_succ, Nat.mul_comm], ← pow_add]
      congr 1; omega
    have h2m : 2 * 2 ^ (k - (r' + 1)) = 2 ^ (k - r') := by
      rw [show k - r' = (k - (r' + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
    have hstep := swar_step_spec (s := 2 ^ r') (m := 2 ^ (k - (r' + 1))) (by positivity) hW hy_lt
      (by rw [h2m]; exact hy_b)
    rw [show 2 * 2 ^ r' = 2 ^ (r' + 1) by rw [pow_succ, Nat.mul_comm]] at hstep
    rw [h2m, hy_sum] at hstep
    exact ⟨hstep.1, hstep.2.2.1, hstep.2.2.2⟩

private lemma prime_count_Ioc_eq_bitCount {start W subW offset : ℕ}
    (ps : List (ℕ × ℕ))
    (h1 : ∀ pd ∈ ps, Nat.Prime pd.1 ∧ Odd pd.1 ∧ pd.2 = mkPat W pd.1)
    (h2 : ∀ q : ℕ, Nat.Prime q → Odd q → q * q ≤ 2 * (start + W) → ∃ d, (q, d) ∈ ps)
    (hsub : offset + subW ≤ W) (hpos : 1 ≤ start + offset) :
    let pm := sieveBlock start W ((1 <<< W) - 1) ps
    let chunk := (pm >>> offset) &&& ((1 <<< subW) - 1)
    ((Finset.Ioc (2 * (start + offset)) (2 * (start + offset + subW))).filter Nat.Prime).card =
      bitCount subW chunk := by
  intro pm chunk
  unfold bitCount
  refine Finset.card_bij (fun p _ => (p - (2 * (start + offset) + 1)) / 2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    obtain ⟨⟨hlo, hhi⟩, hpr⟩ := hp
    have hp_odd : Odd p := by
      rcases Nat.even_or_odd p with ⟨k, hk⟩ | hodd
      · have h2dvd : 2 ∣ p := ⟨k, by omega⟩
        rcases hpr.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
      · exact hodd
    obtain ⟨m, rfl⟩ := hp_odd
    have hi : (2 * m + 1 - (2 * (start + offset) + 1)) / 2 < subW := by omega
    refine ⟨Finset.mem_range.mpr hi, ?_⟩
    dsimp [chunk]
    rw [Nat.testBit_and, one_shiftLeft_eq_two_pow, testBit_two_pow_sub_one, decide_eq_true hi,
      Bool.and_true, Nat.testBit_shiftRight]
    have hidx : offset + (2 * m + 1 - (2 * (start + offset) + 1)) / 2 < W := by omega
    have hval : 2 * (start + (offset + (2 * m + 1 - (2 * (start + offset) + 1)) / 2)) + 1 = 2 * m + 1 := by
      omega
    rw [testBit_sieveBlock start W ps h1 h2 _ hidx (by omega), hval]
    exact hpr
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    have hodd1 : Odd p1 := by
      rcases Nat.even_or_odd p1 with ⟨k, hk⟩ | hodd
      · rcases hp1.2.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩ with h | h <;> omega
      · exact hodd
    have hodd2 : Odd p2 := by
      rcases Nat.even_or_odd p2 with ⟨k, hk⟩ | hodd
      · rcases hp2.2.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩ with h | h <;> omega
      · exact hodd
    obtain ⟨m1, rfl⟩ := hodd1
    obtain ⟨m2, rfl⟩ := hodd2
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hlt, htb⟩ := hi
    dsimp [chunk] at htb
    rw [Nat.testBit_and, one_shiftLeft_eq_two_pow, testBit_two_pow_sub_one, decide_eq_true hlt,
      Bool.and_true, Nat.testBit_shiftRight] at htb
    have hpr : Nat.Prime (2 * (start + (offset + i)) + 1) :=
      (testBit_sieveBlock start W ps h1 h2 (offset + i) (by omega) (by omega)).mp htb
    refine ⟨2 * (start + (offset + i)) + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, hpr⟩

-- ============================================================================
-- Section 4: Certified Finite Walk [2, 2^24] & Kernel Verification
-- ============================================================================

structure State where
  a : ℕ
  piVal : ℕ
  logLo : ℕ
  logHi : ℕ
  liLo : ℕ
  liHi : ℕ
  thLo : ℕ
  thHi : ℕ
  ok : Bool

def PI_HI_NUM : ℕ := 31415927
def PI_HI_DEN : ℕ := 10000000

def checkInterval (aChk pLo pHi logChkLo liLoChk liHiNew : ℕ) : Bool :=
  let errUp := pHi * S - liLoChk
  let errLo := liHiNew - pLo * S
  let err := if errUp >= errLo then errUp else errLo
  let lhs := 8 * PI_HI_NUM * err
  let rhs := PI_HI_DEN * logChkLo
  Nat.ble (lhs * lhs) (aChk * rhs * rhs)

def stepChunk (subW : ℕ) (masks : List (ℕ × ℕ)) (doCheck : Bool)
    (st : State) (chunk : ℕ) : State :=
  let step := 2 * subW
  let a := st.a
  let b := a + step
  let lMidHi := st.logHi + dLogHi (2 * a + step) (2 * a)
  let lNextLo := st.logLo + dLogLo b a
  let lNextHi := st.logHi + dLogHi b a
  let dliLo := (step * S * S) / lMidHi
  let dliHi := (step * S * S) / (2 * st.logLo) + (step * S * S) / (2 * lNextLo) + 2
  let newLiLo := st.liLo + dliLo
  let newLiHi := st.liHi + dliHi
  let cnt := popcountMasks masks chunk
  let newPi := st.piVal + cnt
  let newThLo := st.thLo + cnt * st.logLo
  let newThHi := st.thHi + cnt * lNextHi
  let ok' :=
    if !doCheck then st.ok
    else if a == 2656 then
      let pLo := newPi
      let lChkLo := st.logLo + dLogLo 2657 2656
      let liLoChk := st.liLo + (S * S) / (st.logHi + dLogHi 5313 5312)
      st.ok && checkInterval 2657 pLo newPi lChkLo liLoChk newLiHi
    else
      st.ok && checkInterval a st.piVal newPi st.logLo st.liLo newLiHi
  { a := b, piVal := newPi, logLo := lNextLo, logHi := lNextHi,
    liLo := newLiLo, liHi := newLiHi, thLo := newThLo, thHi := newThHi, ok := ok' }

def runChunks (subW : ℕ) (masks : List (ℕ × ℕ)) (subMask : ℕ) (doCheck : Bool) :
    ℕ → ℕ → State → State
  | 0, _, st => st
  | k + 1, pm, st =>
    let st' := stepChunk subW masks doCheck st (pm &&& subMask)
    runChunks subW masks subMask doCheck k (pm >>> subW) st'

def initWalkGo : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → State
  | 0, _, logLo, logHi, liLo, liHi =>
    { a := 16, piVal := 6, logLo := logLo, logHi := logHi,
      liLo := liLo, liHi := liHi,
      thLo := 10309952000, thHi := 10309952300, ok := true }
  | fuel + 1, k, logLo, logHi, liLo, liHi =>
    let lMidHi := logHi + dLogHi (2 * k + 1) (2 * k)
    let lNextLo := logLo + dLogLo (k + 1) k
    let lNextHi := logHi + dLogHi (k + 1) k
    let dliLo := (S * S) / (4 * lMidHi)
    let dliHi := (S * S) / (8 * logLo) + (S * S) / (8 * lNextLo) + 2
    initWalkGo fuel (k + 1) lNextLo lNextHi (liLo + dliLo) (liHi + dliHi)

def initWalk : State :=
  initWalkGo 56 8 693147180 693147181 1045163700 1045163900

def runBlocksGo (ps : List (ℕ × ℕ)) (W full : ℕ)
    (subW : ℕ) (masks : List (ℕ × ℕ)) (subMask : ℕ)
    (chunksPerBlock : ℕ) : ℕ → ℕ → State → State
  | 0, _, st => st
  | rem + 1, b, st =>
    let pm := sieveBlock (b * W) W full ps
    let st' := runChunks subW masks subMask true chunksPerBlock pm st
    runBlocksGo ps W full subW masks subMask chunksPerBlock rem (b + 1) st'

def runBlocks (ps : List (ℕ × ℕ)) (W full : ℕ)
    (subW : ℕ) (masks : List (ℕ × ℕ)) (subMask : ℕ)
    (startBlock numBlocks : ℕ) (st : State) : State :=
  runBlocksGo ps W full subW masks subMask (W / subW) numBlocks startBlock st

def runFullCert : State :=
  let W := 131072
  let full := (1 <<< W) - 1
  let ps := oddPrimeTable 4096 W
  let pm0 := sieveBlock 0 W full ps
  let st0 := initWalk
  let m2 := mkSwarMasks 2
  let st1 := runChunks 2 m2 3 false 660 (pm0 >>> 8) st0
  let m1 := mkSwarMasks 1
  let st2 := runChunks 1 m1 1 true 720 (pm0 >>> 1328) st1
  let m8 := mkSwarMasks 8
  let st3 := runChunks 8 m8 ((1 <<< 8) - 1) true 768 (pm0 >>> 2048) st2
  let m32 := mkSwarMasks 32
  let st4 := runChunks 32 m32 ((1 <<< 32) - 1) true 768 (pm0 >>> 8192) st3
  let m256 := mkSwarMasks 256
  let st5a := runChunks 256 m256 ((1 <<< 256) - 1) true 384 (pm0 >>> 32768) st4
  let st5 := runBlocks ps W full 256 m256 ((1 <<< 256) - 1) 1 1 st5a
  let m1024 := mkSwarMasks 1024
  let st6 := runBlocks ps W full 1024 m1024 ((1 <<< 1024) - 1) 2 6 st5
  let m2048 := mkSwarMasks 2048
  runBlocks ps W full 2048 m2048 ((1 <<< 2048) - 1) 8 56 st6

def checkFinal (st : State) : Bool :=
  let NS := 16777216 * S
  st.ok &&
  (st.a == 16777216) &&
  (st.piVal == 1077871) &&
  Nat.ble st.thHi NS &&
  Nat.ble (st.piVal * S) st.liLo &&
  Nat.ble ((NS - st.thLo) * S) ((80 * S + (st.liLo - st.piVal * S)) * st.logLo) &&
  Nat.ble ((st.liHi - st.piVal * S) * st.logHi) (80 * S * st.logHi + (NS - st.thHi) * S)

set_option maxRecDepth 20000 in
theorem full_cert_ok : checkFinal runFullCert = true := by
  decide +kernel

-- Soundness of the finite walk
noncomputable def discrepancy (x : ℝ) : ℝ :=
  (Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val)

noncomputable def endpoint (x : ℝ) : ℝ :=
  (Chebyshev.theta x - x) / Real.log x

noncomputable def adjusted (x : ℝ) : ℝ :=
  discrepancy x - endpoint x

private def StateInv (checkedUpTo : ℕ) (st : State) : Prop :=
  16 ≤ st.a ∧ st.a ≤ 16777216 ∧ Even st.a ∧
  0 < st.logLo ∧
  st.piVal = Nat.primeCounting st.a ∧
  (st.logLo : ℝ) / (S : ℝ) ≤ Real.log (st.a : ℝ) ∧
  Real.log (st.a : ℝ) ≤ (st.logHi : ℝ) / (S : ℝ) ∧
  (st.liLo : ℝ) / (S : ℝ) ≤ (∫ t in (2 : ℝ)..(st.a : ℝ), 1 / Real.log t) + li2Val ∧
  (∫ t in (2 : ℝ)..(st.a : ℝ), 1 / Real.log t) + li2Val ≤ (st.liHi : ℝ) / (S : ℝ) ∧
  (st.thLo : ℝ) / (S : ℝ) ≤ Chebyshev.theta (st.a : ℝ) ∧
  Chebyshev.theta (st.a : ℝ) ≤ (st.thHi : ℝ) / (S : ℝ) ∧
  (st.ok = true → ∀ x : ℝ, 2657 ≤ x → x ≤ (checkedUpTo : ℝ) →
    |discrepancy x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi))

private lemma pi_lt_PI_HI : Real.pi < (PI_HI_NUM : ℝ) / (PI_HI_DEN : ℝ) := by
  have h := Real.pi_lt_d20
  norm_num [PI_HI_NUM, PI_HI_DEN]
  linarith

private lemma checkInterval_sound {aChk pLo pHi logChkLo liLoChk liHiNew : ℕ}
    (hchk : checkInterval aChk pLo pHi logChkLo liLoChk liHiNew = true)
    (ha0 : 0 < aChk)
    {x : ℝ} (hax : (aChk : ℝ) ≤ x)
    (hp1 : (pLo : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ))
    (hp2 : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (pHi : ℝ))
    (hlog : (logChkLo : ℝ) / (S : ℝ) ≤ Real.log x)
    (hli1 : (liLoChk : ℝ) / (S : ℝ) ≤ (∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val)
    (hli2 : (∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val ≤ (liHiNew : ℝ) / (S : ℝ)) :
    |discrepancy x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi) := by
  unfold checkInterval at hchk
  dsimp only at hchk
  rw [Nat.ble_eq] at hchk
  set errUp := pHi * S - liLoChk
  set errLo := liHiNew - pLo * S
  set err := if errUp ≥ errLo then errUp else errLo
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hdisc_le : |discrepancy x| ≤ (err : ℝ) / (S : ℝ) := by
    unfold discrepancy
    rw [abs_le]
    have hup : (Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val) ≤
        (errUp : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ hS]
      have h1 : (pHi : ℝ) * (S : ℝ) - (liLoChk : ℝ) ≤ (errUp : ℝ) := by
        rcases le_total liLoChk (pHi * S) with hle | hle
        · have : ((pHi * S - liLoChk : ℕ) : ℝ) = (pHi : ℝ) * (S : ℝ) - (liLoChk : ℝ) := by
            rw [Nat.cast_sub hle, Nat.cast_mul]
          linarith
        · have hleR : (pHi : ℝ) * (S : ℝ) ≤ (liLoChk : ℝ) := by exact_mod_cast hle
          have : (0 : ℝ) ≤ (errUp : ℝ) := Nat.cast_nonneg _
          linarith
      have hli1' : (liLoChk : ℝ) ≤ ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val) * (S : ℝ) :=
        (div_le_iff₀ hS).mp hli1
      nlinarith
    have hlo : -((errLo : ℝ) / (S : ℝ)) ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val) := by
      rw [neg_le, ← neg_add_eq_sub, neg_add', le_div_iff₀ hS]
      have h1 : (liHiNew : ℝ) - (pLo : ℝ) * (S : ℝ) ≤ (errLo : ℝ) := by
        rcases le_total (pLo * S) liHiNew with hle | hle
        · have : ((liHiNew - pLo * S : ℕ) : ℝ) = (liHiNew : ℝ) - (pLo : ℝ) * (S : ℝ) := by
            rw [Nat.cast_sub hle, Nat.cast_mul]
          linarith
        · have hleR : (liHiNew : ℝ) ≤ (pLo : ℝ) * (S : ℝ) := by exact_mod_cast hle
          have : (0 : ℝ) ≤ (errLo : ℝ) := Nat.cast_nonneg _
          linarith
      have hli2' : ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val) * (S : ℝ) ≤ (liHiNew : ℝ) :=
        (le_div_iff₀ hS).mp hli2
      nlinarith
    have he1 : (errUp : ℝ) ≤ (err : ℝ) := by
      dsimp [err]; split_ifs with h
      · exact le_rfl
      · exact_mod_cast (show errUp ≤ errLo by omega)
    have he2 : (errLo : ℝ) ≤ (err : ℝ) := by
      dsimp [err]; split_ifs with h
      · exact_mod_cast h
      · exact le_rfl
    constructor
    · have : (errLo : ℝ) / (S : ℝ) ≤ (err : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right he2 hS.le
      linarith
    · exact hup.trans (div_le_div_of_nonneg_right he1 hS.le)
  have hsq : ((8 * PI_HI_NUM * err : ℕ) : ℝ) ^ 2 ≤
      (aChk : ℝ) * ((PI_HI_DEN * logChkLo : ℕ) : ℝ) ^ 2 := by
    have hnat : (8 * PI_HI_NUM * err) * (8 * PI_HI_NUM * err) ≤
        aChk * (PI_HI_DEN * logChkLo) * (PI_HI_DEN * logChkLo) := hchk
    have hR : ((8 * PI_HI_NUM * err : ℕ) : ℝ) * ((8 * PI_HI_NUM * err : ℕ) : ℝ) ≤
        (aChk : ℝ) * ((PI_HI_DEN * logChkLo : ℕ) : ℝ) * ((PI_HI_DEN * logChkLo : ℕ) : ℝ) := by
      exact_mod_cast hnat
    nlinarith
  have hlin : (8 : ℝ) * (PI_HI_NUM : ℝ) * (err : ℝ) ≤
      Real.sqrt (aChk : ℝ) * ((PI_HI_DEN : ℝ) * (logChkLo : ℝ)) := by
    have hnn1 : 0 ≤ (8 : ℝ) * (PI_HI_NUM : ℝ) * (err : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (aChk : ℝ) * ((PI_HI_DEN : ℝ) * (logChkLo : ℝ)) := by positivity
    have hsq' : ((8 : ℝ) * (PI_HI_NUM : ℝ) * (err : ℝ)) ^ 2 ≤
        (Real.sqrt (aChk : ℝ) * ((PI_HI_DEN : ℝ) * (logChkLo : ℝ))) ^ 2 := by
      conv_rhs => rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg aChk)]
      push_cast at hsq
      linarith
    nlinarith
  have hpi : Real.pi ≤ (PI_HI_NUM : ℝ) / (PI_HI_DEN : ℝ) := pi_lt_PI_HI.le
  have hbound : (err : ℝ) / (S : ℝ) ≤ Real.sqrt (aChk : ℝ) * ((logChkLo : ℝ) / (S : ℝ)) / (8 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    have hden : (0 : ℝ) < (PI_HI_DEN : ℝ) := by norm_num [PI_HI_DEN]
    have h8pi : 8 * Real.pi * (PI_HI_DEN : ℝ) ≤ 8 * (PI_HI_NUM : ℝ) := by
      have := (le_div_iff₀ hden).mp hpi
      linarith
    have hmul : (err : ℝ) * (8 * Real.pi * (PI_HI_DEN : ℝ)) ≤
        (err : ℝ) * (8 * (PI_HI_NUM : ℝ)) := mul_le_mul_of_nonneg_left h8pi (Nat.cast_nonneg _)
    have hmul2 : (err : ℝ) * (8 * Real.pi) ≤ Real.sqrt (aChk : ℝ) * (logChkLo : ℝ) := by
      nlinarith
    calc (err : ℝ) / (S : ℝ) * (8 * Real.pi)
        = (err : ℝ) * (8 * Real.pi) / (S : ℝ) := by ring
      _ ≤ (Real.sqrt (aChk : ℝ) * (logChkLo : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hmul2 hS.le
      _ = Real.sqrt (aChk : ℝ) * ((logChkLo : ℝ) / (S : ℝ)) := by ring
  have hmono : Real.sqrt (aChk : ℝ) * ((logChkLo : ℝ) / (S : ℝ)) / (8 * Real.pi) ≤
      Real.sqrt x * Real.log x / (8 * Real.pi) := by
    gcongr
  exact hdisc_le.trans (hbound.trans hmono)

private lemma initWalkGo_inv (fuel k logLo logHi liLo liHi : ℕ)
    (hk8 : 8 ≤ k) (hsum : fuel + k = 64)
    (hlogPos : 0 < logLo)
    (hlog1 : (logLo : ℝ) / (S : ℝ) ≤ Real.log ((k : ℝ) / 4))
    (hlog2 : Real.log ((k : ℝ) / 4) ≤ (logHi : ℝ) / (S : ℝ))
    (hli1 : (liLo : ℝ) / (S : ℝ) ≤ (∫ t in (2 : ℝ)..((k : ℝ) / 4), 1 / Real.log t) + li2Val)
    (hli2 : (∫ t in (2 : ℝ)..((k : ℝ) / 4), 1 / Real.log t) + li2Val ≤ (liHi : ℝ) / (S : ℝ)) :
    StateInv 2656 (initWalkGo fuel k logLo logHi liLo liHi) := by
  induction fuel generalizing k logLo logHi liLo liHi with
  | zero =>
    have hk_eq : k = 64 := by omega
    subst hk_eq
    have h16 : ((64 : ℕ) : ℝ) / 4 = (16 : ℝ) := by norm_num
    rw [h16] at hlog1 hlog2 hli1 hli2
    obtain ⟨hth1, hth2⟩ := theta_16_bounds
    unfold initWalkGo
    dsimp only [StateInv]
    refine ⟨by omega, by omega, ⟨8, by omega⟩, hlogPos, by decide, hlog1, hlog2, hli1, hli2, hth1, hth2, ?_⟩
    intro _ x hx1 hx2; norm_num at hx2; linarith
  | succ fuel ih =>
    unfold initWalkGo
    dsimp only
    have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
    have hlogLo_pos : (0 : ℝ) < (logLo : ℝ) := by exact_mod_cast hlogPos
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have ha_gt1 : (1 : ℝ) < (k : ℝ) / 4 := by
      have : (8 : ℝ) ≤ k := by exact_mod_cast hk8
      linarith
    have hab : (k : ℝ) / 4 ≤ ((k + 1 : ℕ) : ℝ) / 4 := by push_cast; linarith
    obtain ⟨hd1_lo, hd1_hi⟩ := dLog_bounds (u := k + 1) (v := k) (by omega) (by omega)
    obtain ⟨_, hdm_hi⟩ := dLog_bounds (u := 2 * k + 1) (v := 2 * k) (by omega) (by omega)
    have hnext_log_eq : Real.log (((k + 1 : ℕ) : ℝ) / 4) =
        Real.log ((k : ℝ) / 4) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [hk_pos.ne']
    have hmid_log_eq : Real.log (((k : ℝ) / 4 + ((k + 1 : ℕ) : ℝ) / 4) / 2) =
        Real.log ((k : ℝ) / 4) + Real.log (((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp [hk_pos.ne']; ring
    have hlNext1 : ((logLo + dLogLo (k + 1) k : ℕ) : ℝ) / (S : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / 4) := by
      rw [hnext_log_eq]
      have hsp : ((logLo + dLogLo (k + 1) k : ℕ) : ℝ) / (S : ℝ) =
          (logLo : ℝ) / (S : ℝ) + (dLogLo (k + 1) k : ℝ) / (S : ℝ) := by push_cast; ring
      linarith
    have hlNext2 : Real.log (((k + 1 : ℕ) : ℝ) / 4) ≤ ((logHi + dLogHi (k + 1) k : ℕ) : ℝ) / (S : ℝ) := by
      rw [hnext_log_eq]
      have hsp : ((logHi + dLogHi (k + 1) k : ℕ) : ℝ) / (S : ℝ) =
          (logHi : ℝ) / (S : ℝ) + (dLogHi (k + 1) k : ℝ) / (S : ℝ) := by push_cast; ring
      linarith
    have hlMid2 : Real.log (((k : ℝ) / 4 + ((k + 1 : ℕ) : ℝ) / 4) / 2) ≤
        ((logHi + dLogHi (2 * k + 1) (2 * k) : ℕ) : ℝ) / (S : ℝ) := by
      rw [hmid_log_eq]
      have hsp : ((logHi + dLogHi (2 * k + 1) (2 * k) : ℕ) : ℝ) / (S : ℝ) =
          (logHi : ℝ) / (S : ℝ) + (dLogHi (2 * k + 1) (2 * k) : ℝ) / (S : ℝ) := by push_cast; ring
      linarith
    have hmid_pos : 0 < logHi + dLogHi (2 * k + 1) (2 * k) := by
      have h1 : (0 : ℝ) < (logHi : ℝ) / (S : ℝ) := lt_of_lt_of_le (Real.log_pos ha_gt1) hlog2
      have h2 : (0 : ℝ) < (logHi : ℝ) := (div_pos_iff_of_pos_right hS).mp h1
      have : 0 < logHi := by exact_mod_cast h2
      omega
    have hnext_pos : 0 < logLo + dLogLo (k + 1) k := by omega
    have hdli_lo : ((S * S / (4 * (logHi + dLogHi (2 * k + 1) (2 * k))) : ℕ) : ℝ) / (S : ℝ) ≤
        ∫ t in ((k : ℝ) / 4)..(((k + 1 : ℕ) : ℝ) / 4), 1 / Real.log t := by
      have h1 := nat_div_le_real_div (S * S) (4 * (logHi + dLogHi (2 * k + 1) (2 * k))) (by positivity)
      have h2 := inv_log_midpoint_le ha_gt1 hab
      have hsub : ((k + 1 : ℕ) : ℝ) / 4 - (k : ℝ) / 4 = 1 / 4 := by push_cast; ring
      rw [hsub] at h2
      have hml_pos : 0 < Real.log (((k : ℝ) / 4 + ((k + 1 : ℕ) : ℝ) / 4) / 2) :=
        Real.log_pos (by linarith)
      have h3 : (S : ℝ) / (4 * ((logHi + dLogHi (2 * k + 1) (2 * k) : ℕ) : ℝ)) ≤
          (1 / 4 : ℝ) / Real.log (((k : ℝ) / 4 + ((k + 1 : ℕ) : ℝ) / 4) / 2) := by
        rw [div_le_div_iff₀ (by positivity) hml_pos]
        have := (le_div_iff₀ hS).mp hlMid2
        linarith
      calc ((S * S / (4 * (logHi + dLogHi (2 * k + 1) (2 * k))) : ℕ) : ℝ) / (S : ℝ)
          ≤ (((S * S : ℕ) : ℝ) / ((4 * (logHi + dLogHi (2 * k + 1) (2 * k)) : ℕ) : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right h1 hS.le
        _ = (S : ℝ) / (4 * ((logHi + dLogHi (2 * k + 1) (2 * k) : ℕ) : ℝ)) := by
            push_cast; field_simp [hS.ne']
        _ ≤ _ := h3.trans h2
    have hdli_hi : ∫ t in ((k : ℝ) / 4)..(((k + 1 : ℕ) : ℝ) / 4), 1 / Real.log t ≤
        (((S * S / (8 * logLo) + S * S / (8 * (logLo + dLogLo (k + 1) k)) + 2 : ℕ) : ℝ) / (S : ℝ)) := by
      have h2 := inv_log_le_trapezoid ha_gt1 hab
      have hsub : ((k + 1 : ℕ) : ℝ) / 4 - (k : ℝ) / 4 = 1 / 4 := by push_cast; ring
      rw [hsub] at h2
      have h1a := real_div_le_nat_div_add_one (S * S) (8 * logLo) (by positivity)
      have h1b := real_div_le_nat_div_add_one (S * S) (8 * (logLo + dLogLo (k + 1) k)) (by positivity)
      have ha_inv : 1 / Real.log ((k : ℝ) / 4) ≤ (S : ℝ) / (logLo : ℝ) := by
        rw [div_le_div_iff₀ (Real.log_pos ha_gt1) hlogLo_pos]
        have := (div_le_iff₀ hS).mp hlog1
        linarith
      have hb_inv : 1 / Real.log (((k + 1 : ℕ) : ℝ) / 4) ≤
          (S : ℝ) / ((logLo + dLogLo (k + 1) k : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (Real.log_pos (by linarith)) (by exact_mod_cast hnext_pos)]
        have := (div_le_iff₀ hS).mp hlNext1
        linarith
      have hsum_inv : (1 / 4 : ℝ) / 2 * (1 / Real.log ((k : ℝ) / 4) + 1 / Real.log (((k + 1 : ℕ) : ℝ) / 4)) ≤
          (((S * S : ℕ) : ℝ) / ((8 * logLo : ℕ) : ℝ) +
            ((S * S : ℕ) : ℝ) / ((8 * (logLo + dLogLo (k + 1) k) : ℕ) : ℝ)) / (S : ℝ) := by
        have hstep : (1 / 4 : ℝ) / 2 * ((S : ℝ) / (logLo : ℝ) + (S : ℝ) / ((logLo + dLogLo (k + 1) k : ℕ) : ℝ)) =
            (((S * S : ℕ) : ℝ) / ((8 * logLo : ℕ) : ℝ) +
              ((S * S : ℕ) : ℝ) / ((8 * (logLo + dLogLo (k + 1) k) : ℕ) : ℝ)) / (S : ℝ) := by
          push_cast
          field_simp [hS.ne', hlogLo_pos.ne', (show (0 : ℝ) < (logLo + dLogLo (k + 1) k : ℕ) by exact_mod_cast hnext_pos).ne']
          ring
        rw [← hstep]
        linarith
      calc ∫ t in ((k : ℝ) / 4)..(((k + 1 : ℕ) : ℝ) / 4), 1 / Real.log t
          ≤ (((S * S : ℕ) : ℝ) / ((8 * logLo : ℕ) : ℝ) +
              ((S * S : ℕ) : ℝ) / ((8 * (logLo + dLogLo (k + 1) k) : ℕ) : ℝ)) / (S : ℝ) := h2.trans hsum_inv
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hS.le
            push_cast at h1a h1b ⊢; linarith
    have hk2 : (2 : ℝ) ≤ (k : ℝ) / 4 := by
      have : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
      linarith
    have hadj : ∫ t in (2 : ℝ)..(((k + 1 : ℕ) : ℝ) / 4), 1 / Real.log t =
        (∫ t in (2 : ℝ)..((k : ℝ) / 4), 1 / Real.log t) +
          ∫ t in ((k : ℝ) / 4)..(((k + 1 : ℕ) : ℝ) / 4), 1 / Real.log t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (inv_log_integrable (by norm_num) hk2)
        (inv_log_integrable ha_gt1 hab)).symm
    apply ih (k + 1) _ _ _ _ (by omega) (by omega) hnext_pos hlNext1 hlNext2
    · rw [hadj]
      have hsp : ((liLo + S * S / (4 * (logHi + dLogHi (2 * k + 1) (2 * k))) : ℕ) : ℝ) / (S : ℝ) =
          (liLo : ℝ) / (S : ℝ) + ((S * S / (4 * (logHi + dLogHi (2 * k + 1) (2 * k))) : ℕ) : ℝ) / (S : ℝ) := by
        push_cast; ring
      linarith
    · rw [hadj]
      have hsp : ((liHi + (S * S / (8 * logLo) + S * S / (8 * (logLo + dLogLo (k + 1) k)) + 2) : ℕ) : ℝ) / (S : ℝ) =
          (liHi : ℝ) / (S : ℝ) + ((S * S / (8 * logLo) + S * S / (8 * (logLo + dLogLo (k + 1) k)) + 2 : ℕ) : ℝ) / (S : ℝ) := by
        push_cast; ring
      linarith

private lemma initWalk_inv : StateInv 2656 initWalk := by
  unfold initWalk
  obtain ⟨hli1, hli2⟩ := li2Val_bounds
  have h2 : ((8 : ℕ) : ℝ) / 4 = 2 := by norm_num
  apply initWalkGo_inv 56 8 693147180 693147181 1045163700 1045163900 (by omega) (by omega) (by decide)
  · rw [h2]; norm_num [S]; linarith [Real.log_two_gt_d9]
  · rw [h2]; norm_num [S]; linarith [Real.log_two_lt_d9]
  · rw [h2, intervalIntegral.integral_same, zero_add]; exact hli1
  · rw [h2, intervalIntegral.integral_same, zero_add]; exact hli2

private lemma primeCounting_succ_of_not_prime (n : ℕ) (hn : ¬ Nat.Prime (n + 1)) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_neg hn, Nat.add_zero]

private lemma stepChunk_inv {subW k checkedUpTo : ℕ} {doCheck : Bool} {st : State} {chunk : ℕ}
    (hsubW : subW = 2 ^ k)
    (hchunk_lt : chunk < 2 ^ subW)
    (hcnt_eq : bitCount subW chunk = ((Finset.Ioc st.a (st.a + 2 * subW)).filter Nat.Prime).card)
    (hbound_b : st.a + 2 * subW ≤ 16777216)
    (hchk_align : doCheck = true → (st.a = 2656 ∧ subW = 1) ∨ (2658 ≤ st.a ∧ checkedUpTo = st.a))
    (hinv : StateInv checkedUpTo st) :
    StateInv (if doCheck then st.a + 2 * subW else checkedUpTo)
      (stepChunk subW (mkSwarMasks subW) doCheck st chunk) := by
  obtain ⟨ha16, ha_ub, ha_even, hlogPos, hpi, hlog1, hlog2, hli1, hli2, hth1, hth2, hok⟩ := hinv
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hsubW_pos : 0 < subW := by rw [hsubW]; positivity
  set step := 2 * subW
  set a := st.a
  set b := a + step
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show a ≤ b by omega)
  have hlogLo_pos : (0 : ℝ) < (st.logLo : ℝ) := by exact_mod_cast hlogPos
  obtain ⟨hd_lo, hd_hi⟩ := dLog_bounds (u := b) (v := a) (by omega) (by omega)
  obtain ⟨_, hdm_hi⟩ := dLog_bounds (u := 2 * a + step) (v := 2 * a) (by omega) (by omega)
  have hnext_log_eq : Real.log (b : ℝ) = Real.log (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := by
    rw [← Real.log_mul ha_pos.ne' (by positivity), mul_div_cancel₀ _ ha_pos.ne']
  have hmid_log_eq : Real.log (((a : ℝ) + (b : ℝ)) / 2) =
      Real.log (a : ℝ) + Real.log (((2 * a + step : ℕ) : ℝ) / ((2 * a : ℕ) : ℝ)) := by
    rw [← Real.log_mul ha_pos.ne' (by positivity)]
    congr 1; push_cast [b]; field_simp [ha_pos.ne']; ring
  set lMidHi := st.logHi + dLogHi (2 * a + step) (2 * a)
  set lNextLo := st.logLo + dLogLo b a
  set lNextHi := st.logHi + dLogHi b a
  have hlNext1 : (lNextLo : ℝ) / (S : ℝ) ≤ Real.log (b : ℝ) := by
    rw [hnext_log_eq]
    have hsp : (lNextLo : ℝ) / (S : ℝ) = (st.logLo : ℝ) / (S : ℝ) + (dLogLo b a : ℝ) / (S : ℝ) := by
      dsimp [lNextLo]; push_cast; ring
    linarith
  have hlNext2 : Real.log (b : ℝ) ≤ (lNextHi : ℝ) / (S : ℝ) := by
    rw [hnext_log_eq]
    have hsp : (lNextHi : ℝ) / (S : ℝ) = (st.logHi : ℝ) / (S : ℝ) + (dLogHi b a : ℝ) / (S : ℝ) := by
      dsimp [lNextHi]; push_cast; ring
    linarith
  have hlMid2 : Real.log (((a : ℝ) + (b : ℝ)) / 2) ≤ (lMidHi : ℝ) / (S : ℝ) := by
    rw [hmid_log_eq]
    have hsp : (lMidHi : ℝ) / (S : ℝ) = (st.logHi : ℝ) / (S : ℝ) + (dLogHi (2 * a + step) (2 * a) : ℝ) / (S : ℝ) := by
      dsimp [lMidHi]; push_cast; ring
    linarith
  have hmid_pos : 0 < lMidHi := by
    have h1 : (0 : ℝ) < (st.logHi : ℝ) / (S : ℝ) := lt_of_lt_of_le (Real.log_pos ha_gt1) hlog2
    have h2 : (0 : ℝ) < (st.logHi : ℝ) := (div_pos_iff_of_pos_right hS).mp h1
    have : 0 < st.logHi := by exact_mod_cast h2
    omega
  have hnext_pos : 0 < lNextLo := by omega
  -- Integral increment bounds
  have hdli_lo : ((step * S * S / lMidHi : ℕ) : ℝ) / (S : ℝ) ≤ ∫ t in (a : ℝ)..(b : ℝ), 1 / Real.log t := by
    have h1 := nat_div_le_real_div (step * S * S) lMidHi hmid_pos
    have h2 := inv_log_midpoint_le ha_gt1 hab
    have hsub : (b : ℝ) - (a : ℝ) = (step : ℝ) := by push_cast [b]; ring
    rw [hsub] at h2
    have hml_pos : 0 < Real.log (((a : ℝ) + (b : ℝ)) / 2) := Real.log_pos (by linarith)
    have h3 : (step : ℝ) * (S : ℝ) / (lMidHi : ℝ) ≤ (step : ℝ) / Real.log (((a : ℝ) + (b : ℝ)) / 2) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hmid_pos) hml_pos]
      have := (le_div_iff₀ hS).mp hlMid2
      nlinarith [show (0 : ℝ) ≤ (step : ℝ) by positivity]
    calc ((step * S * S / lMidHi : ℕ) : ℝ) / (S : ℝ)
        ≤ (((step * S * S : ℕ) : ℝ) / (lMidHi : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right h1 hS.le
      _ = (step : ℝ) * (S : ℝ) / (lMidHi : ℝ) := by push_cast; field_simp [hS.ne']
      _ ≤ _ := h3.trans h2
  have hdli_hi : ∫ t in (a : ℝ)..(b : ℝ), 1 / Real.log t ≤
      (((step * S * S / (2 * st.logLo) + step * S * S / (2 * lNextLo) + 2 : ℕ) : ℝ) / (S : ℝ)) := by
    have h2 := inv_log_le_trapezoid ha_gt1 hab
    have hsub : (b : ℝ) - (a : ℝ) = (step : ℝ) := by push_cast [b]; ring
    rw [hsub] at h2
    have h1a := real_div_le_nat_div_add_one (step * S * S) (2 * st.logLo) (by positivity)
    have h1b := real_div_le_nat_div_add_one (step * S * S) (2 * lNextLo) (by positivity)
    have ha_inv : 1 / Real.log (a : ℝ) ≤ (S : ℝ) / (st.logLo : ℝ) := by
      rw [div_le_div_iff₀ (Real.log_pos ha_gt1) hlogLo_pos]
      linarith [(div_le_iff₀ hS).mp hlog1]
    have hb_inv : 1 / Real.log (b : ℝ) ≤ (S : ℝ) / (lNextLo : ℝ) := by
      rw [div_le_div_iff₀ (Real.log_pos (by linarith)) (by exact_mod_cast hnext_pos)]
      linarith [(div_le_iff₀ hS).mp hlNext1]
    have hsum_inv : (step : ℝ) / 2 * (1 / Real.log (a : ℝ) + 1 / Real.log (b : ℝ)) ≤
        (((step * S * S : ℕ) : ℝ) / ((2 * st.logLo : ℕ) : ℝ) +
          ((step * S * S : ℕ) : ℝ) / ((2 * lNextLo : ℕ) : ℝ)) / (S : ℝ) := by
      have hstep : (step : ℝ) / 2 * ((S : ℝ) / (st.logLo : ℝ) + (S : ℝ) / (lNextLo : ℝ)) =
          (((step * S * S : ℕ) : ℝ) / ((2 * st.logLo : ℕ) : ℝ) +
            ((step * S * S : ℕ) : ℝ) / ((2 * lNextLo : ℕ) : ℝ)) / (S : ℝ) := by
        push_cast
        field_simp [hS.ne', hlogLo_pos.ne', (show (0 : ℝ) < (lNextLo : ℝ) by exact_mod_cast hnext_pos).ne']
      rw [← hstep]
      have hst_nn : (0 : ℝ) ≤ (step : ℝ) / 2 := by positivity
      exact mul_le_mul_of_nonneg_left (add_le_add ha_inv hb_inv) hst_nn
    calc ∫ t in (a : ℝ)..(b : ℝ), 1 / Real.log t
        ≤ (((step * S * S : ℕ) : ℝ) / ((2 * st.logLo : ℕ) : ℝ) +
            ((step * S * S : ℕ) : ℝ) / ((2 * lNextLo : ℕ) : ℝ)) / (S : ℝ) := h2.trans hsum_inv
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hS.le
          push_cast at h1a h1b ⊢; linarith
  have hadj : ∫ t in (2 : ℝ)..(b : ℝ), 1 / Real.log t =
      (∫ t in (2 : ℝ)..(a : ℝ), 1 / Real.log t) + ∫ t in (a : ℝ)..(b : ℝ), 1 / Real.log t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (inv_log_integrable (by norm_num) (by exact_mod_cast (show 2 ≤ a by omega)))
      (inv_log_integrable ha_gt1 hab)).symm
  -- Prime count & theta increment
  have hpop : popcountMasks (mkSwarMasks subW) chunk =
      ((Finset.Ioc a b).filter Nat.Prime).card := by
    rw [hsubW] at hchunk_lt ⊢
    rw [popcountMasks_eq_bitCount k chunk hchunk_lt, ← hsubW]
    exact hcnt_eq
  have hpi_new : st.piVal + popcountMasks (mkSwarMasks subW) chunk = Nat.primeCounting b := by
    rw [hpi, hpop, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    have hsplit : (Finset.Ioc 0 b).filter Nat.Prime =
        (Finset.Ioc 0 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases le_or_gt p a with h | h
        · exact Or.inl ⟨⟨h1, h⟩, hp⟩
        · exact Or.inr ⟨⟨h, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc 0 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
      omega
    have hle1 : Nat.primesLE a = (Finset.Ioc 0 a).filter Nat.Prime := by
      ext p; simp only [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor <;> rintro ⟨⟨h1, h2⟩, hp⟩ <;> exact ⟨⟨by omega, h2⟩, hp⟩
    have hle2 : Nat.primesLE b = (Finset.Ioc 0 b).filter Nat.Prime := by
      ext p; simp only [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor <;> rintro ⟨⟨h1, h2⟩, hp⟩ <;> exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hle1, hle2, hsplit, Finset.card_union_of_disjoint hdisj]
  have htheta_diff : Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log b, Chebyshev.theta_eq_sum_primesLE_log a]
    have hle1 : Nat.primesLE a = (Finset.Ioc 0 a).filter Nat.Prime := by
      ext p; simp only [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor <;> rintro ⟨⟨h1, h2⟩, hp⟩ <;> exact ⟨⟨by omega, h2⟩, hp⟩
    have hle2 : Nat.primesLE b = (Finset.Ioc 0 b).filter Nat.Prime := by
      ext p; simp only [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor <;> rintro ⟨⟨h1, h2⟩, hp⟩ <;> exact ⟨⟨by omega, h2⟩, hp⟩
    have hsplit : (Finset.Ioc 0 b).filter Nat.Prime =
        (Finset.Ioc 0 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases le_or_gt p a with h | h
        · exact Or.inl ⟨⟨h1, h⟩, hp⟩
        · exact Or.inr ⟨⟨h, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc 0 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hle1, hle2, hsplit, Finset.sum_union hdisj]
    ring
  have hth_lo_inc : ((popcountMasks (mkSwarMasks subW) chunk * st.logLo : ℕ) : ℝ) / (S : ℝ) ≤
      Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) := by
    rw [hpop, htheta_diff]
    have h1 : (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (a : ℝ) ≤
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact Real.log_le_log ha_pos (by exact_mod_cast hp.1.1.le)
    calc ((((Finset.Ioc a b).filter Nat.Prime).card * st.logLo : ℕ) : ℝ) / (S : ℝ)
        = (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * ((st.logLo : ℝ) / (S : ℝ)) := by
          push_cast; ring
      _ ≤ (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (a : ℝ) :=
          mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _)
      _ ≤ _ := h1
  have hth_hi_inc : Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) ≤
      ((popcountMasks (mkSwarMasks subW) chunk * lNextHi : ℕ) : ℝ) / (S : ℝ) := by
    rw [hpop, htheta_diff]
    have h1 : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) ≤
        (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (b : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hp.1.2)
    calc ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ)
        ≤ (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (b : ℝ) := h1
      _ ≤ (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * ((lNextHi : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hlNext2 (Nat.cast_nonneg _)
      _ = ((((Finset.Ioc a b).filter Nat.Prime).card * lNextHi : ℕ) : ℝ) / (S : ℝ) := by
          push_cast; ring
  unfold stepChunk
  dsimp only [StateInv]
  refine ⟨by omega, hbound_b, ?_, hnext_pos, hpi_new, hlNext1, hlNext2, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := ha_even
    exact ⟨m + subW, by omega⟩
  · rw [hadj]
    have hsp : ((st.liLo + step * S * S / lMidHi : ℕ) : ℝ) / (S : ℝ) =
        (st.liLo : ℝ) / (S : ℝ) + ((step * S * S / lMidHi : ℕ) : ℝ) / (S : ℝ) := by push_cast; ring
    linarith
  · rw [hadj]
    have hsp : ((st.liHi + (step * S * S / (2 * st.logLo) + step * S * S / (2 * lNextLo) + 2) : ℕ) : ℝ) / (S : ℝ) =
        (st.liHi : ℝ) / (S : ℝ) +
          ((step * S * S / (2 * st.logLo) + step * S * S / (2 * lNextLo) + 2 : ℕ) : ℝ) / (S : ℝ) := by push_cast; ring
    linarith
  · have hsp : ((st.thLo + popcountMasks (mkSwarMasks subW) chunk * st.logLo : ℕ) : ℝ) / (S : ℝ) =
        (st.thLo : ℝ) / (S : ℝ) + ((popcountMasks (mkSwarMasks subW) chunk * st.logLo : ℕ) : ℝ) / (S : ℝ) := by
      push_cast; ring
    linarith
  · have hsp : ((st.thHi + popcountMasks (mkSwarMasks subW) chunk * lNextHi : ℕ) : ℝ) / (S : ℝ) =
        (st.thHi : ℝ) / (S : ℝ) + ((popcountMasks (mkSwarMasks subW) chunk * lNextHi : ℕ) : ℝ) / (S : ℝ) := by
      push_cast; ring
    linarith
  · intro hok' x hx1 hx2
    cases doCheck with
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at hok' ⊢
      exact hok hok' x hx1 hx2
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok' hx2 ⊢
      rcases hchk_align rfl with ⟨ha2656, hsub1⟩ | ⟨ha2658, hchk_eq⟩
      · have ha_beq : (st.a == 2656) = true := by
          dsimp only [a] at ha2656; simp [ha2656]
        simp only [ha_beq, ↓reduceIte, Bool.and_eq_true] at hok'
        have hb2658 : b = 2658 := by dsimp [b, step, a]; omega
        have hx_le : x ≤ 2658 := by
          have hbR : (b : ℝ) = 2658 := by exact_mod_cast hb2658
          linarith
        have hfl_eq : ⌊x⌋₊ = 2657 ∨ ⌊x⌋₊ = 2658 := by
          have h1 : 2657 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
          have h2 : ⌊x⌋₊ ≤ 2658 := Nat.floor_le_of_le (by exact_mod_cast hx_le)
          omega
        have hpi_eq : Nat.primeCounting ⌊x⌋₊ = st.piVal + popcountMasks (mkSwarMasks subW) chunk := by
          rw [hpi_new, hb2658]
          rcases hfl_eq with hfl | hfl
          · rw [hfl]
            have hnotp : ¬ Nat.Prime (2657 + 1) := fun h => by
              have := h.eq_one_or_self_of_dvd 2 ⟨1329, rfl⟩; omega
            have hpc : Nat.primeCounting 2658 = Nat.primeCounting 2657 :=
              (congrArg Nat.primeCounting (rfl : (2658 : ℕ) = 2657 + 1)).trans
                (primeCounting_succ_of_not_prime 2657 hnotp)
            exact hpc.symm
          · rw [hfl]
        -- li(2657) lower bound
        obtain ⟨hd56_lo, _⟩ := dLog_bounds (u := 2657) (v := 2656) (by decide) (by decide)
        obtain ⟨_, hd5313_hi⟩ := dLog_bounds (u := 5313) (v := 5312) (by decide) (by decide)
        have hlog2657 : ((st.logLo + dLogLo 2657 2656 : ℕ) : ℝ) / (S : ℝ) ≤ Real.log x := by
          have h1 : Real.log (2657 : ℝ) = Real.log (2656 : ℝ) + Real.log ((2657 : ℝ) / 2656) := by
            rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
          have hlog1' : (st.logLo : ℝ) / (S : ℝ) ≤ Real.log (2656 : ℝ) := by
            simpa [ha2656] using hlog1
          calc ((st.logLo + dLogLo 2657 2656 : ℕ) : ℝ) / (S : ℝ)
              = (st.logLo : ℝ) / (S : ℝ) + (dLogLo 2657 2656 : ℝ) / (S : ℝ) := by push_cast; ring
            _ ≤ Real.log (2657 : ℝ) := by rw [h1]; linarith
            _ ≤ Real.log x := Real.log_le_log (by norm_num) hx1
        have hli2657 : ((st.liLo + S * S / (st.logHi + dLogHi 5313 5312) : ℕ) : ℝ) / (S : ℝ) ≤
            (∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val := by
          have hmid56 : Real.log (((2656 : ℝ) + 2657) / 2) =
              Real.log (2656 : ℝ) + Real.log ((5313 : ℝ) / 5312) := by
            rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
          have hlog2' : Real.log (2656 : ℝ) ≤ (st.logHi : ℝ) / (S : ℝ) := by
            simpa [ha2656] using hlog2
          have hli1' : (st.liLo : ℝ) / (S : ℝ) ≤ (∫ t in (2 : ℝ)..(2656 : ℝ), 1 / Real.log t) + li2Val := by
            simpa [ha2656] using hli1
          have hmid_hi' : Real.log (((2656 : ℝ) + 2657) / 2) ≤
              ((st.logHi + dLogHi 5313 5312 : ℕ) : ℝ) / (S : ℝ) := by
            rw [hmid56]
            have hsp : ((st.logHi + dLogHi 5313 5312 : ℕ) : ℝ) / (S : ℝ) =
                (st.logHi : ℝ) / (S : ℝ) + (dLogHi 5313 5312 : ℝ) / (S : ℝ) := by push_cast; ring
            linarith
          have hpos56 : 0 < st.logHi + dLogHi 5313 5312 := by
            have h1 : (0 : ℝ) < (st.logHi : ℝ) / (S : ℝ) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2'
            have h2 : (0 : ℝ) < (st.logHi : ℝ) := (div_pos_iff_of_pos_right hS).mp h1
            have : 0 < st.logHi := by exact_mod_cast h2
            omega
          have hstep56 : ((S * S / (st.logHi + dLogHi 5313 5312) : ℕ) : ℝ) / (S : ℝ) ≤
              ∫ t in (2656 : ℝ)..2657, 1 / Real.log t := by
            have h1 := nat_div_le_real_div (S * S) (st.logHi + dLogHi 5313 5312) hpos56
            have h2 := inv_log_midpoint_le (a := 2656) (b := 2657) (by norm_num) (by norm_num)
            have h3 : (S : ℝ) / ((st.logHi + dLogHi 5313 5312 : ℕ) : ℝ) ≤
                ((2657 : ℝ) - 2656) / Real.log (((2656 : ℝ) + 2657) / 2) := by
              rw [div_le_div_iff₀ (by exact_mod_cast hpos56) (Real.log_pos (by norm_num))]
              have := (le_div_iff₀ hS).mp hmid_hi'
              linarith
            calc ((S * S / (st.logHi + dLogHi 5313 5312) : ℕ) : ℝ) / (S : ℝ)
                ≤ (((S * S : ℕ) : ℝ) / ((st.logHi + dLogHi 5313 5312 : ℕ) : ℝ)) / (S : ℝ) :=
                  div_le_div_of_nonneg_right h1 hS.le
              _ = (S : ℝ) / ((st.logHi + dLogHi 5313 5312 : ℕ) : ℝ) := by
                  push_cast; field_simp [hS.ne']
              _ ≤ _ := h3.trans h2
          have hadj1 : ∫ t in (2 : ℝ)..2657, 1 / Real.log t =
              (∫ t in (2 : ℝ)..2656, 1 / Real.log t) + ∫ t in (2656 : ℝ)..2657, 1 / Real.log t :=
            (intervalIntegral.integral_add_adjacent_intervals
              (inv_log_integrable (by norm_num) (by norm_num))
              (inv_log_integrable (by norm_num) (by norm_num))).symm
          have hadj2 : ∫ t in (2 : ℝ)..2657, 1 / Real.log t ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (inv_log_integrable (a := 2) (b := 2657) (by norm_num) (by norm_num))
              (inv_log_integrable (a := 2657) (b := x) (by norm_num) hx1)
            have hnn : 0 ≤ ∫ t in (2657 : ℝ)..x, 1 / Real.log t :=
              intervalIntegral.integral_nonneg hx1 fun t ht =>
                div_nonneg zero_le_one (Real.log_nonneg (by linarith [ht.1]))
            linarith
          have hsp : ((st.liLo + S * S / (st.logHi + dLogHi 5313 5312) : ℕ) : ℝ) / (S : ℝ) =
              (st.liLo : ℝ) / (S : ℝ) + ((S * S / (st.logHi + dLogHi 5313 5312) : ℕ) : ℝ) / (S : ℝ) := by
            push_cast; ring
          linarith
        have hli_up : (∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val ≤
            ((st.liHi + (step * S * S / (2 * st.logLo) + step * S * S / (2 * lNextLo) + 2) : ℕ) : ℝ) / (S : ℝ) := by
          have hmono_int : ∫ t in (2 : ℝ)..x, 1 / Real.log t ≤ ∫ t in (2 : ℝ)..(b : ℝ), 1 / Real.log t := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (inv_log_integrable (a := 2) (b := x) (by norm_num) (by linarith))
              (inv_log_integrable (a := x) (b := b) (by linarith) hx2)
            have hnn : 0 ≤ ∫ t in x..(b : ℝ), 1 / Real.log t :=
              intervalIntegral.integral_nonneg hx2 fun t ht =>
                div_nonneg zero_le_one (Real.log_nonneg (by linarith [ht.1]))
            linarith
          rw [hadj] at hmono_int
          have hsp : ((st.liHi + (step * S * S / (2 * st.logLo) + step * S * S / (2 * lNextLo) + 2) : ℕ) : ℝ) / (S : ℝ) =
              (st.liHi : ℝ) / (S : ℝ) +
                ((step * S * S / (2 * st.logLo) + step * S * S / (2 * lNextLo) + 2 : ℕ) : ℝ) / (S : ℝ) := by
            push_cast; ring
          linarith
        exact checkInterval_sound hok'.2 (by decide) hx1 (by rw [hpi_eq]) (by rw [hpi_eq])
          hlog2657 hli2657 hli_up
      · have ha_ne : (st.a == 2656) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp only [ha_ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok'
        rcases le_or_gt x (a : ℝ) with hx_old | hx_new
        · exact hok hok'.1 x hx1 (by simpa [hchk_eq] using hx_old)
        · have hax : (a : ℝ) ≤ x := hx_new.le
          have hp1 : (st.piVal : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
            rw [hpi]
            exact_mod_cast Nat.monotone_primeCounting (Nat.le_floor (by exact_mod_cast hax))
          have hp2 : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ ((st.piVal + popcountMasks (mkSwarMasks subW) chunk : ℕ) : ℝ) := by
            rw [hpi_new]
            exact_mod_cast Nat.monotone_primeCounting (Nat.floor_le_of_le (by exact_mod_cast hx2))
          have hlogx : (st.logLo : ℝ) / (S : ℝ) ≤ Real.log x :=
            hlog1.trans (Real.log_le_log ha_pos hax)
          have hlix1 : (st.liLo : ℝ) / (S : ℝ) ≤ (∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (inv_log_integrable (a := 2) (b := a) (by norm_num) (by exact_mod_cast (show 2 ≤ a by omega)))
              (inv_log_integrable ha_gt1 hax)
            have hnn : 0 ≤ ∫ t in (a : ℝ)..x, 1 / Real.log t :=
              intervalIntegral.integral_nonneg hax fun t ht =>
                div_nonneg zero_le_one (Real.log_nonneg (by linarith [ht.1]))
            linarith
          have hlix2 : (∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2Val ≤
              ((st.liHi + (step * S * S / (2 * st.logLo) + step * S * S / (2 * lNextLo) + 2) : ℕ) : ℝ) / (S : ℝ) := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (inv_log_integrable (a := 2) (b := x) (by norm_num) (by linarith))
              (inv_log_integrable (by linarith) hx2)
            have hnn : 0 ≤ ∫ t in x..(b : ℝ), 1 / Real.log t :=
              intervalIntegral.integral_nonneg hx2 fun t ht =>
                div_nonneg zero_le_one (Real.log_nonneg (by linarith [ht.1]))
            rw [hadj] at this
            have hsp : ((st.liHi + (step * S * S / (2 * st.logLo) + step * S * S / (2 * lNextLo) + 2) : ℕ) : ℝ) / (S : ℝ) =
                (st.liHi : ℝ) / (S : ℝ) +
                  ((step * S * S / (2 * st.logLo) + step * S * S / (2 * lNextLo) + 2 : ℕ) : ℝ) / (S : ℝ) := by
              push_cast; ring
            linarith
          exact checkInterval_sound hok'.2 (by omega) hax hp1 hp2 hlogx hlix1 hlix2

private lemma runChunks_inv {start W subW k : ℕ} {ps : List (ℕ × ℕ)}
    (hsubW : subW = 2 ^ k)
    (h1 : ∀ pd ∈ ps, Nat.Prime pd.1 ∧ Odd pd.1 ∧ pd.2 = mkPat W pd.1)
    (h2 : ∀ q : ℕ, Nat.Prime q → Odd q → q * q ≤ 2 * (start + W) → ∃ d, (q, d) ∈ ps)
    (doCheck : Bool) :
    ∀ (cnt offset checkedUpTo : ℕ) (st : State),
      offset + cnt * subW ≤ W →
      1 ≤ start + offset →
      st.a = 2 * (start + offset) →
      2 * (start + offset + cnt * subW) ≤ 16777216 →
      (doCheck = true →
        (st.a = 2656 ∧ subW = 1) ∨ (2658 ≤ st.a ∧ checkedUpTo = st.a)) →
      StateInv checkedUpTo st →
      StateInv (if doCheck then (if cnt = 0 then checkedUpTo else st.a + 2 * (cnt * subW)) else checkedUpTo)
        (runChunks subW (mkSwarMasks subW) ((1 <<< subW) - 1) doCheck cnt
          ((sieveBlock start W ((1 <<< W) - 1) ps) >>> offset) st) := by
  intro cnt
  induction cnt with
  | zero =>
    intro offset checkedUpTo st _ _ _ _ _ hinv
    simp [runChunks]
    exact hinv
  | succ cnt' ih =>
    intro offset checkedUpTo st hoff hpos ha_eq hub halign hinv
    simp only [runChunks]
    set pm := sieveBlock start W ((1 <<< W) - 1) ps
    have hchunk_lt : ((pm >>> offset) &&& ((1 <<< subW) - 1)) < 2 ^ subW := by
      rw [one_shiftLeft_eq_two_pow]
      have hle : ((pm >>> offset) &&& (2 ^ subW - 1)) ≤ 2 ^ subW - 1 := Nat.and_le_right
      have h1' : 1 ≤ 2 ^ subW := Nat.one_le_pow _ _ (by decide)
      omega
    have hcnt_eq : bitCount subW ((pm >>> offset) &&& ((1 <<< subW) - 1)) =
        ((Finset.Ioc st.a (st.a + 2 * subW)).filter Nat.Prime).card := by
      have h := prime_count_Ioc_eq_bitCount (start := start) (W := W) (subW := subW)
        (offset := offset) ps h1 h2 (by nlinarith) hpos
      dsimp only at h
      rw [ha_eq, show 2 * (start + offset) + 2 * subW = 2 * (start + offset + subW) by omega]
      exact h.symm
    have hst' := stepChunk_inv hsubW hchunk_lt hcnt_eq (by nlinarith) halign hinv
    have hshift : (pm >>> offset) >>> subW = pm >>> (offset + subW) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add]
    rw [hshift]
    set st' := stepChunk subW (mkSwarMasks subW) doCheck st ((pm >>> offset) &&& ((1 <<< subW) - 1))
    have ha' : st'.a = 2 * (start + (offset + subW)) := by
      change st.a + 2 * subW = _; omega
    have halign' : doCheck = true →
        (st'.a = 2656 ∧ subW = 1) ∨ (2658 ≤ st'.a ∧ (if doCheck then st.a + 2 * subW else checkedUpTo) = st'.a) := by
      intro hdc
      simp only [hdc, ↓reduceIte]
      right
      rcases halign hdc with ⟨h2656, hsub1⟩ | ⟨h2658, _⟩
      · exact ⟨by change 2658 ≤ st.a + 2 * subW; omega, rfl⟩
      · exact ⟨by change 2658 ≤ st.a + 2 * subW; omega, rfl⟩
    have hrec := ih (offset + subW) (if doCheck then st.a + 2 * subW else checkedUpTo) st'
      (by nlinarith) (by omega) ha' (by nlinarith) halign' hst'
    cases doCheck with
    | false =>
      simpa using hrec
    | true =>
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hrec ⊢
      cases cnt' with
      | zero =>
        simpa [ha', show st.a + 2 * (1 * subW) = st.a + 2 * subW by ring] using hrec
      | succ cnt'' =>
        have heq_end : st'.a + 2 * ((cnt'' + 1) * subW) = st.a + 2 * ((cnt'' + 1 + 1) * subW) := by
          change st.a + 2 * subW + _ = _; ring
        simpa [heq_end] using hrec

private lemma runChunks_a (subW : ℕ) (masks : List (ℕ × ℕ)) (subMask : ℕ) (doCheck : Bool)
    (n pm : ℕ) (st : State) :
    (runChunks subW masks subMask doCheck n pm st).a = st.a + 2 * (n * subW) := by
  induction n generalizing pm st with
  | zero => simp [runChunks]
  | succ n' ih =>
    simp only [runChunks, ih]
    change (st.a + 2 * subW) + _ = _; ring

private lemma runBlocksGo_a (ps : List (ℕ × ℕ)) (W full subW : ℕ)
    (masks : List (ℕ × ℕ)) (subMask chunksPerBlock rem b : ℕ) (st : State) :
    (runBlocksGo ps W full subW masks subMask chunksPerBlock rem b st).a =
      st.a + 2 * (rem * (chunksPerBlock * subW)) := by
  induction rem generalizing b st with
  | zero => simp [runBlocksGo]
  | succ rem' ih =>
    simp only [runBlocksGo, ih, runChunks_a]
    ring

private lemma runBlocksGo_inv {W subW k : ℕ} {ps : List (ℕ × ℕ)}
    (hsubW : subW = 2 ^ k) (hW_div : subW ∣ W) (hW_pos : 0 < W)
    (h1 : ∀ pd ∈ ps, Nat.Prime pd.1 ∧ Odd pd.1 ∧ pd.2 = mkPat W pd.1)
    (h2 : ∀ q : ℕ, Nat.Prime q → Odd q → q * q ≤ 16777216 → ∃ d, (q, d) ∈ ps) :
    ∀ (rem b : ℕ) (st : State),
      1 ≤ b →
      2 * ((b + rem) * W) ≤ 16777216 →
      2658 ≤ st.a →
      st.a = 2 * (b * W) →
      StateInv st.a st →
      StateInv (2 * ((b + rem) * W))
        (runBlocksGo ps W ((1 <<< W) - 1) subW (mkSwarMasks subW) ((1 <<< subW) - 1)
          (W / subW) rem b st) := by
  intro rem
  induction rem with
  | zero =>
    intro b st _ _ _ ha_eq hinv
    simp only [runBlocksGo, Nat.add_zero]
    rwa [← ha_eq]
  | succ rem' ih =>
    intro b st hb1 hmax ha2658 ha_eq hinv
    unfold runBlocksGo
    dsimp only
    have hmul_eq : (W / subW) * subW = W := Nat.div_mul_cancel hW_div
    have hchunks_ne : W / subW ≠ 0 := by
      intro h0; rw [h0, Nat.zero_mul] at hmul_eq; omega
    have h2_blk : ∀ q : ℕ, Nat.Prime q → Odd q → q * q ≤ 2 * (b * W + W) → ∃ d, (q, d) ∈ ps := by
      intro q hq hqo hqsq
      apply h2 q hq hqo
      have : b * W + W ≤ (b + (rem' + 1)) * W := by
        rw [show b * W + W = (b + 1) * W by ring]
        exact Nat.mul_le_mul_right W (by omega)
      omega
    have hrc := runChunks_inv (start := b * W) (W := W) (subW := subW) (k := k)
      (ps := ps) hsubW h1 h2_blk true (W / subW) 0 st.a st
      (by rw [Nat.zero_add, hmul_eq])
      (by nlinarith)
      (by rw [Nat.add_zero]; exact ha_eq)
      (by
        rw [Nat.add_zero, hmul_eq]
        have : b * W + W ≤ (b + (rem' + 1)) * W := by
          rw [show b * W + W = (b + 1) * W by ring]
          exact Nat.mul_le_mul_right W (by omega)
        omega)
      (fun _ => Or.inr ⟨ha2658, rfl⟩)
      hinv
    simp only [↓reduceIte, hchunks_ne, Nat.shiftRight_zero] at hrc
    set st' := runChunks subW (mkSwarMasks subW) ((1 <<< subW) - 1) true (W / subW)
      (sieveBlock (b * W) W ((1 <<< W) - 1) ps) st
    have ha'_eq : st'.a = 2 * ((b + 1) * W) := by
      rw [runChunks_a, hmul_eq, ha_eq]; ring
    have hchecked_eq : st.a + 2 * (W / subW * subW) = st'.a := by
      rw [hmul_eq, ha_eq, ha'_eq]; ring
    rw [hchecked_eq] at hrc
    have hres := ih (b + 1) st' (by omega) (by rw [show b + 1 + rem' = b + (rem' + 1) by omega]; exact hmax)
      (by omega) ha'_eq hrc
    rwa [show b + 1 + rem' = b + (rem' + 1) by omega] at hres

private lemma initWalkGo_a (fuel k logLo logHi liLo liHi : ℕ) :
    (initWalkGo fuel k logLo logHi liLo liHi).a = 16 := by
  induction fuel generalizing k logLo logHi liLo liHi with
  | zero => rfl
  | succ fuel ih => exact ih _ _ _ _ _

private lemma runFullCert_inv : StateInv 16777216 runFullCert := by
  unfold runFullCert
  dsimp only
  obtain ⟨h1, h2'⟩ := oddPrimeTable_spec 4096 131072 (by decide)
  have h2_all : ∀ q : ℕ, Nat.Prime q → Odd q → q * q ≤ 16777216 → ∃ d, (q, d) ∈ oddPrimeTable 4096 131072 := by
    intro q hq hqo hsq
    exact h2' q hq hqo (by nlinarith)
  have h2_blk0 : ∀ q : ℕ, Nat.Prime q → Odd q → q * q ≤ 2 * (0 + 131072) →
      ∃ d, (q, d) ∈ oddPrimeTable 4096 131072 := fun q hq hqo hsq => h2_all q hq hqo (by omega)
  have hst0 := initWalk_inv
  have ha0 : initWalk.a = 16 := initWalkGo_a 56 8 _ _ _ _
  have hst1 := runChunks_inv (start := 0) (W := 131072) (subW := 2) (k := 1)
    (ps := oddPrimeTable 4096 131072) rfl h1 h2_blk0 false 660 8 2656 initWalk
    (by decide) (by decide) (by omega) (by decide) (by intro h; cases h) hst0
  simp only [Bool.false_eq_true, ↓reduceIte] at hst1
  set st1 := runChunks 2 (mkSwarMasks 2) 3 false 660
    ((sieveBlock 0 131072 ((1 <<< 131072) - 1) (oddPrimeTable 4096 131072)) >>> 8) initWalk
  have ha1 : st1.a = 2656 := by rw [runChunks_a, ha0]
  have hst2 := runChunks_inv (start := 0) (W := 131072) (subW := 1) (k := 0)
    (ps := oddPrimeTable 4096 131072) rfl h1 h2_blk0 true 720 1328 2656 st1
    (by decide) (by decide) (by omega) (by decide) (fun _ => Or.inl ⟨ha1, rfl⟩) hst1
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, ha1] at hst2
  set st2 := runChunks 1 (mkSwarMasks 1) 1 true 720
    ((sieveBlock 0 131072 ((1 <<< 131072) - 1) (oddPrimeTable 4096 131072)) >>> 1328) st1
  have ha2 : st2.a = 4096 := by rw [runChunks_a, ha1]
  have hst3 := runChunks_inv (start := 0) (W := 131072) (subW := 8) (k := 3)
    (ps := oddPrimeTable 4096 131072) rfl h1 h2_blk0 true 768 2048 4096 st2
    (by decide) (by decide) (by omega) (by decide) (fun _ => Or.inr ⟨by omega, ha2.symm⟩) hst2
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, ha2] at hst3
  set st3 := runChunks 8 (mkSwarMasks 8) ((1 <<< 8) - 1) true 768
    ((sieveBlock 0 131072 ((1 <<< 131072) - 1) (oddPrimeTable 4096 131072)) >>> 2048) st2
  have ha3 : st3.a = 16384 := by rw [runChunks_a, ha2]
  have hst4 := runChunks_inv (start := 0) (W := 131072) (subW := 32) (k := 5)
    (ps := oddPrimeTable 4096 131072) rfl h1 h2_blk0 true 768 8192 16384 st3
    (by decide) (by decide) (by omega) (by decide) (fun _ => Or.inr ⟨by omega, ha3.symm⟩) hst3
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, ha3] at hst4
  set st4 := runChunks 32 (mkSwarMasks 32) ((1 <<< 32) - 1) true 768
    ((sieveBlock 0 131072 ((1 <<< 131072) - 1) (oddPrimeTable 4096 131072)) >>> 8192) st3
  have ha4 : st4.a = 65536 := by rw [runChunks_a, ha3]
  have hst5a := runChunks_inv (start := 0) (W := 131072) (subW := 256) (k := 8)
    (ps := oddPrimeTable 4096 131072) rfl h1 h2_blk0 true 384 32768 65536 st4
    (by decide) (by decide) (by omega) (by decide) (fun _ => Or.inr ⟨by omega, ha4.symm⟩) hst4
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, ha4] at hst5a
  set st5a := runChunks 256 (mkSwarMasks 256) ((1 <<< 256) - 1) true 384
    ((sieveBlock 0 131072 ((1 <<< 131072) - 1) (oddPrimeTable 4096 131072)) >>> 32768) st4
  have ha5a : st5a.a = 262144 := by rw [runChunks_a, ha4]
  have hst5a' : StateInv st5a.a st5a := by rw [ha5a]; exact hst5a
  have hst5 : StateInv 524288
      (runBlocks (oddPrimeTable 4096 131072) 131072 ((1 <<< 131072) - 1) 256 (mkSwarMasks 256)
        ((1 <<< 256) - 1) 1 1 st5a) :=
    runBlocksGo_inv (W := 131072) (subW := 256) (k := 8)
      (ps := oddPrimeTable 4096 131072) rfl (by decide) (by decide) h1 h2_all 1 1 st5a
      (by decide) (by decide) (by omega) (by omega) hst5a'
  set st5 := runBlocks (oddPrimeTable 4096 131072) 131072 ((1 <<< 131072) - 1) 256 (mkSwarMasks 256)
    ((1 <<< 256) - 1) 1 1 st5a
  have ha5 : st5.a = 524288 := by
    change (runBlocksGo _ 131072 _ 256 _ _ (131072 / 256) 1 1 st5a).a = 524288
    rw [runBlocksGo_a, ha5a]
  have hst5' : StateInv st5.a st5 := by rw [ha5]; exact hst5
  have hst6 : StateInv 2097152
      (runBlocks (oddPrimeTable 4096 131072) 131072 ((1 <<< 131072) - 1) 1024 (mkSwarMasks 1024)
        ((1 <<< 1024) - 1) 2 6 st5) :=
    runBlocksGo_inv (W := 131072) (subW := 1024) (k := 10)
      (ps := oddPrimeTable 4096 131072) rfl (by decide) (by decide) h1 h2_all 6 2 st5
      (by decide) (by decide) (by omega) (by omega) hst5'
  set st6 := runBlocks (oddPrimeTable 4096 131072) 131072 ((1 <<< 131072) - 1) 1024 (mkSwarMasks 1024)
    ((1 <<< 1024) - 1) 2 6 st5
  have ha6 : st6.a = 2097152 := by
    change (runBlocksGo _ 131072 _ 1024 _ _ (131072 / 1024) 6 2 st5).a = 2097152
    rw [runBlocksGo_a, ha5]
  have hst6' : StateInv st6.a st6 := by rw [ha6]; exact hst6
  exact runBlocksGo_inv (W := 131072) (subW := 2048) (k := 11)
    (ps := oddPrimeTable 4096 131072) rfl (by decide) (by decide) h1 h2_all 56 8 st6
    (by decide) (by decide) (by omega) (by omega) hst6'

private lemma finite_range_and_anchor_of (st : State) (hinv : StateInv 16777216 st)
    (hok : checkFinal st = true) :
    (∀ x : ℝ, 2657 ≤ x → x ≤ 16777216 → |discrepancy x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi)) ∧
    |adjusted 16777216| ≤ 80 := by
  unfold checkFinal at hok
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hok_flag, ha_eq⟩, _⟩, hth_le⟩, hpi_le⟩, hadj_up⟩, hadj_lo⟩ := hok
  obtain ⟨_, _, _, hlogPos, hpi, hlog1, hlog2, hli1, hli2, hth1, hth2, hfin⟩ := hinv
  refine ⟨hfin hok_flag, ?_⟩
  rw [ha_eq] at hpi hlog1 hlog2 hli1 hli2 hth1 hth2
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hN : (16777216 : ℝ) = ((16777216 : ℕ) : ℝ) := by norm_num
  have hfl : ⌊(16777216 : ℝ)⌋₊ = 16777216 := by norm_num
  have hlogPosR : (0 : ℝ) < (st.logLo : ℝ) := by exact_mod_cast hlogPos
  have hlogN_pos : (0 : ℝ) < Real.log (16777216 : ℝ) := Real.log_pos (by norm_num)
  have hlogHi_pos : (0 : ℝ) < (st.logHi : ℝ) :=
    (div_pos_iff_of_pos_right hS).mp (lt_of_lt_of_le hlogN_pos hlog2)
  have hth_leR : (st.thHi : ℝ) ≤ (16777216 : ℝ) * (S : ℝ) := by exact_mod_cast hth_le
  have hth_le_N : Chebyshev.theta 16777216 ≤ 16777216 := by
    have : (st.thHi : ℝ) / (S : ℝ) ≤ 16777216 := (div_le_iff₀ hS).mpr hth_leR
    exact hth2.trans this
  have hpi_leR : (st.piVal : ℝ) * (S : ℝ) ≤ (st.liLo : ℝ) := by exact_mod_cast hpi_le
  have hadj_upR : (((16777216 * S - st.thLo) * S : ℕ) : ℝ) ≤
      (((80 * S + (st.liLo - st.piVal * S)) * st.logLo : ℕ) : ℝ) := by
    exact_mod_cast hadj_up
  have hadj_loR : (((st.liHi - st.piVal * S) * st.logHi : ℕ) : ℝ) ≤
      ((80 * S * st.logHi + (16777216 * S - st.thHi) * S : ℕ) : ℝ) := by
    exact_mod_cast hadj_lo
  have hthLo_le : st.thLo ≤ 16777216 * S := by
    have : (st.thLo : ℝ) / (S : ℝ) ≤ 16777216 := hth1.trans hth_le_N
    have : (st.thLo : ℝ) ≤ 16777216 * (S : ℝ) := (div_le_iff₀ hS).mp this
    exact_mod_cast this
  have hpi_le_hi : st.piVal * S ≤ st.liHi := by
    have : (st.liLo : ℝ) ≤ (st.liHi : ℝ) :=
      (div_le_div_iff_of_pos_right hS).mp (hli1.trans hli2)
    have : st.liLo ≤ st.liHi := by exact_mod_cast this
    omega
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hthLo_le, Nat.cast_sub hpi_le, Nat.cast_ofNat] at hadj_upR
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hpi_le_hi, Nat.cast_sub hth_le, Nat.cast_ofNat] at hadj_loR
  have hA_lo : (16777216 : ℝ) - (st.thHi : ℝ) / (S : ℝ) ≤ 16777216 - Chebyshev.theta 16777216 := by
    linarith
  have hA_hi : 16777216 - Chebyshev.theta 16777216 ≤ (16777216 : ℝ) - (st.thLo : ℝ) / (S : ℝ) := by
    linarith
  have hA_nn : 0 ≤ (16777216 : ℝ) - (st.thHi : ℝ) / (S : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hS]; linarith
  have hQ_hi : (16777216 - Chebyshev.theta 16777216) / Real.log 16777216 ≤
      ((16777216 : ℝ) * (S : ℝ) - (st.thLo : ℝ)) / (st.logLo : ℝ) := by
    have hnum : (16777216 - Chebyshev.theta 16777216) * (S : ℝ) ≤
        (16777216 : ℝ) * (S : ℝ) - (st.thLo : ℝ) := by
      have h1 : (st.thLo : ℝ) ≤ Chebyshev.theta 16777216 * (S : ℝ) := (div_le_iff₀ hS).mp hth1
      linarith only [h1]
    rw [div_le_div_iff₀ hlogN_pos hlogPosR]
    have hl1 : (st.logLo : ℝ) ≤ Real.log 16777216 * (S : ℝ) := (div_le_iff₀ hS).mp hlog1
    have hnn : 0 ≤ 16777216 - Chebyshev.theta 16777216 := by linarith only [hth_le_N]
    have h1 := mul_le_mul_of_nonneg_left hl1 hnn
    have h2 := mul_le_mul_of_nonneg_right hnum hlogN_pos.le
    linarith only [h1, h2]
  have hQ_lo : ((16777216 : ℝ) * (S : ℝ) - (st.thHi : ℝ)) / (st.logHi : ℝ) ≤
      (16777216 - Chebyshev.theta 16777216) / Real.log 16777216 := by
    have hnum : (16777216 : ℝ) * (S : ℝ) - (st.thHi : ℝ) ≤
        (16777216 - Chebyshev.theta 16777216) * (S : ℝ) := by
      have h1 : Chebyshev.theta 16777216 * (S : ℝ) ≤ (st.thHi : ℝ) := (le_div_iff₀ hS).mp hth2
      linarith only [h1]
    rw [div_le_div_iff₀ hlogHi_pos hlogN_pos]
    have hl2 : Real.log 16777216 * (S : ℝ) ≤ (st.logHi : ℝ) := (le_div_iff₀ hS).mp hlog2
    have hnn : 0 ≤ 16777216 - Chebyshev.theta 16777216 := by linarith only [hth_le_N]
    have h1 := mul_le_mul_of_nonneg_right hnum hlogN_pos.le
    have h2 := mul_le_mul_of_nonneg_left hl2 hnn
    linarith only [h1, h2]
  have hadj_eq : adjusted 16777216 =
      ((st.piVal : ℝ) - ((∫ t in (2 : ℝ)..16777216, 1 / Real.log t) + li2Val)) +
        (16777216 - Chebyshev.theta 16777216) / Real.log 16777216 := by
    unfold adjusted discrepancy endpoint
    rw [hfl, ← hpi]; ring
  rw [hadj_eq, abs_le]
  constructor
  · have hstep : ((st.liHi : ℝ) - (st.piVal : ℝ) * (S : ℝ)) / (S : ℝ) -
        ((16777216 : ℝ) * (S : ℝ) - (st.thHi : ℝ)) / (st.logHi : ℝ) ≤ 80 := by
      rw [sub_le_iff_le_add]
      have hdiv : ((st.liHi : ℝ) - (st.piVal : ℝ) * (S : ℝ)) * (st.logHi : ℝ) ≤
          80 * (S : ℝ) * (st.logHi : ℝ) + ((16777216 : ℝ) * (S : ℝ) - (st.thHi : ℝ)) * (S : ℝ) := by
        linarith
      have hmul : (((st.liHi : ℝ) - (st.piVal : ℝ) * (S : ℝ)) / (S : ℝ)) *
          ((S : ℝ) * (st.logHi : ℝ)) ≤
          (80 + ((16777216 : ℝ) * (S : ℝ) - (st.thHi : ℝ)) / (st.logHi : ℝ)) *
          ((S : ℝ) * (st.logHi : ℝ)) := by
        have h1 : (((st.liHi : ℝ) - (st.piVal : ℝ) * (S : ℝ)) / (S : ℝ)) *
            ((S : ℝ) * (st.logHi : ℝ)) =
            ((st.liHi : ℝ) - (st.piVal : ℝ) * (S : ℝ)) * (st.logHi : ℝ) := by
          field_simp [hS.ne']
        have h2 : (80 + ((16777216 : ℝ) * (S : ℝ) - (st.thHi : ℝ)) / (st.logHi : ℝ)) *
            ((S : ℝ) * (st.logHi : ℝ)) =
            80 * (S : ℝ) * (st.logHi : ℝ) +
              ((16777216 : ℝ) * (S : ℝ) - (st.thHi : ℝ)) * (S : ℝ) := by
          field_simp [hlogHi_pos.ne']
        rw [h1, h2]; exact hdiv
      exact le_of_mul_le_mul_right hmul (mul_pos hS hlogHi_pos)
    have hdisc_lo : -(((st.liHi : ℝ) - (st.piVal : ℝ) * (S : ℝ)) / (S : ℝ)) ≤
        (st.piVal : ℝ) - ((∫ t in (2 : ℝ)..16777216, 1 / Real.log t) + li2Val) := by
      have : ((st.liHi : ℝ) - (st.piVal : ℝ) * (S : ℝ)) / (S : ℝ) =
          (st.liHi : ℝ) / (S : ℝ) - (st.piVal : ℝ) := by field_simp [hS.ne']
      rw [this]; linarith
    linarith
  · have hstep : ((16777216 : ℝ) * (S : ℝ) - (st.thLo : ℝ)) / (st.logLo : ℝ) -
        ((st.liLo : ℝ) - (st.piVal : ℝ) * (S : ℝ)) / (S : ℝ) ≤ 80 := by
      have hdiv : ((16777216 : ℝ) * (S : ℝ) - (st.thLo : ℝ)) * (S : ℝ) ≤
          (80 * (S : ℝ) + ((st.liLo : ℝ) - (st.piVal : ℝ) * (S : ℝ))) *
            (st.logLo : ℝ) := by
        linarith
      have hmul : (((16777216 : ℝ) * (S : ℝ) - (st.thLo : ℝ)) / (st.logLo : ℝ) -
          ((st.liLo : ℝ) - (st.piVal : ℝ) * (S : ℝ)) / (S : ℝ)) *
          ((S : ℝ) * (st.logLo : ℝ)) ≤
          80 * ((S : ℝ) * (st.logLo : ℝ)) := by
        have h1 : (((16777216 : ℝ) * (S : ℝ) - (st.thLo : ℝ)) / (st.logLo : ℝ) -
            ((st.liLo : ℝ) - (st.piVal : ℝ) * (S : ℝ)) / (S : ℝ)) *
            ((S : ℝ) * (st.logLo : ℝ)) =
            ((16777216 : ℝ) * (S : ℝ) - (st.thLo : ℝ)) * (S : ℝ) -
              ((st.liLo : ℝ) - (st.piVal : ℝ) * (S : ℝ)) * (st.logLo : ℝ) := by
          field_simp [hS.ne', hlogPosR.ne']
        rw [h1]; linarith
      exact le_of_mul_le_mul_right hmul (mul_pos hS hlogPosR)
    have hdisc_hi : (st.piVal : ℝ) - ((∫ t in (2 : ℝ)..16777216, 1 / Real.log t) + li2Val) ≤
        -(((st.liLo : ℝ) - (st.piVal : ℝ) * (S : ℝ)) / (S : ℝ)) := by
      have : ((st.liLo : ℝ) - (st.piVal : ℝ) * (S : ℝ)) / (S : ℝ) =
          (st.liLo : ℝ) / (S : ℝ) - (st.piVal : ℝ) := by field_simp [hS.ne']
      rw [this]; linarith
    linarith

private lemma finite_range_and_anchor :
    (∀ x : ℝ, 2657 ≤ x → x ≤ 16777216 → |discrepancy x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi)) ∧
    |adjusted 16777216| ≤ 80 :=
  finite_range_and_anchor_of runFullCert runFullCert_inv full_cert_ok

-- ============================================================================
-- Section 5: Analytic Tail for x >= 2^24 = 16777216
-- ============================================================================

-- Adapted from RhSchoenfeldPsi (PR #4824, Apache-2.0)
private lemma rh_of_half_plane
    (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hzero htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt
  swap
  · exact h s hgt hs1 hzero
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hzero
    norm_num at hzero
  have hw : 1 / 2 < (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hw1 : 1 - s ≠ 1 := fun h0 => hs0 (by linear_combination -h0)
  have hwn : ∀ n : ℕ, 1 - s ≠ -n := by
    intro n h0
    have := congrArg Complex.re h0
    rw [Complex.neg_re, Complex.natCast_re] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hzero] at hfe
  have hζ : riemannZeta (1 - s) ≠ 0 := h _ hw hw1
  have hΓ : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hwn
  have hpow : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h0 => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) h0.1
  have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = 0 := by
    by_contra hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hc) hζ hfe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hsk : s = -2 * (k : ℂ) := by
    have h3 : (Real.pi : ℂ) * (s + 2 * k) = 0 := by linear_combination -2 * hk
    have h4 := (mul_eq_zero.1 h3).resolve_left hπ
    linear_combination h4
  have hk1 : 1 ≤ k := by
    by_contra hk1
    have hk0 : k ≤ 0 := by omega
    rcases eq_or_lt_of_le hk0 with hk0 | hk0
    · exact hs0 (by simp [hsk, hk0])
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : s.re = -2 * (k : ℝ) := by simp [hsk]
      linarith
  refine htriv ⟨(k - 1).toNat, ?_⟩
  have hcast : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_natCast] at hcast
  rw [hcast, hsk]
  push_cast
  ring

private lemma adjusted_increment {a b K : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hbound : ∀ t ∈ Set.Icc a b, |Chebyshev.theta t - t| ≤ K * Real.sqrt t * Real.log t ^ 2) :
    |adjusted b - adjusted a| ≤ 2 * K * (Real.sqrt b - Real.sqrt a) := by
  let u (t : ℝ) := 1 / Real.log t
  let v (t : ℝ) := 1 / Real.log t ^ 2
  let w (t : ℝ) := Chebyshev.theta t / (t * Real.log t ^ 2)
  have hb := ha.trans hab
  have huab : IntervalIntegrable u volume a b := inv_log_integrable (by linarith) hab
  have hu2a : IntervalIntegrable u volume 2 a := inv_log_integrable (by norm_num) ha
  have hv : IntervalIntegrable v volume a b :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith)
  have hw (z : ℝ) (hz : 2 ≤ z) : IntervalIntegrable w volume 2 z :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hz).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq _)
  have hwab : IntervalIntegrable w volume a b := (hw a ha).symm.trans (hw b hb)
  have hder : ∫ t in a..b, u t - v t = b / Real.log b - a / Real.log a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x / Real.log x) _ (huab.sub hv)
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htL := (Real.log_pos (show 1 < t by linarith [ht.1])).ne'
    convert (hasDerivAt_id' t).div (Real.hasDerivAt_log ht0.ne') htL using 1
    dsimp [u, v]; field_simp
  rw [intervalIntegral.integral_sub huab hv] at hder
  have hc (z : ℝ) (hz : 2 ≤ z) : (Nat.primeCounting ⌊z⌋₊ : ℝ) =
      Chebyshev.theta z / Real.log z + ∫ t in (2 : ℝ)..z, w t :=
    Chebyshev.primeCounting_eq_theta_div_log_add_integral hz
  have hid : adjusted b - adjusted a = ∫ t in a..b, w t - v t := by
    change ((Nat.primeCounting ⌊b⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..b, u t) + li2Val) -
        (Chebyshev.theta b - b) / Real.log b) -
      ((Nat.primeCounting ⌊a⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..a, u t) + li2Val) -
        (Chebyshev.theta a - a) / Real.log a) = _
    rw [hc a ha, hc b hb, sub_div, sub_div, intervalIntegral.integral_sub hwab hv]
    linarith only [hder, intervalIntegral.integral_add_adjacent_intervals hu2a huab,
      intervalIntegral.integral_add_adjacent_intervals (hw a ha) hwab]
  have hk : IntervalIntegrable (fun t : ℝ => K / Real.sqrt t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun t ht => (Real.sqrt_pos.2 (by linarith [ht.1])).ne')
  have hval : (∫ t in a..b, K / Real.sqrt t) = 2 * K * (Real.sqrt b - Real.sqrt a) := by
    rw [mul_sub]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => 2 * K * Real.sqrt t) _ hk
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    convert (Real.hasDerivAt_sqrt ht0.ne').const_mul (2 * K) using 1
    ring
  rw [hid, ← hval, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _ hk
  apply Filter.Eventually.of_forall
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have htL := Real.log_pos (show 1 < t by linarith [ht.1])
  have hs := Real.sqrt_pos.2 ht0
  have hsq := Real.sq_sqrt ht0.le
  have heq : w t - v t = (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by
    dsimp [w, v]; field_simp
  rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (mul_pos ht0 (sq_pos_of_pos htL))]
  apply (div_le_div_of_nonneg_right (hbound t ⟨ht.1.le, ht.2⟩) (by positivity)).trans
  apply le_of_eq
  field_simp
  linear_combination K * hsq

private lemma log_le_rpow_quarter {y c : ℝ} (_hy0 : 0 < y) {y0 : ℝ} (hy : y0 ≤ y)
    (hy0_pos : 0 < y0) (hc : 0 < c)
    (hbase : Real.log y0 ≤ c * y0 ^ (1 / 4 : ℝ))
    (hslope : 4 ≤ c * y0 ^ (1 / 4 : ℝ)) :
    Real.log y ≤ c * y ^ (1 / 4 : ℝ) := by
  let g : ℝ → ℝ := fun t => c * t ^ (1 / 4 : ℝ) - Real.log t
  have hgd : ∀ t ∈ Set.Icc y0 y,
      HasDerivAt g (c * (1 / 4 : ℝ) * t ^ ((1 / 4 : ℝ) - 1) - t⁻¹) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hy0_pos ht.1
    have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl ht0.ne')).const_mul c
    have h2 := Real.hasDerivAt_log ht0.ne'
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn g (Set.Icc y0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc y0 y) ?_ ?_ ?_
    · intro t ht; exact (hgd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have ht0 : 0 < t := lt_of_lt_of_le hy0_pos ht'.1
      rw [(hgd t ht').deriv, sub_nonneg]
      have hrp : t ^ ((1 / 4 : ℝ) - 1) = t ^ (1 / 4 : ℝ) * t⁻¹ := by
        rw [Real.rpow_sub ht0, Real.rpow_one, div_eq_mul_inv]
      rw [hrp]
      have hmon : y0 ^ (1 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hy0_pos.le ht'.1 (by norm_num)
      have hc4 : 4 ≤ c * t ^ (1 / 4 : ℝ) := hslope.trans (mul_le_mul_of_nonneg_left hmon hc.le)
      have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht0
      nlinarith
  have h0 := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  dsimp [g] at h0
  linarith

private lemma log_sq_le_4096 {y : ℝ} (hy : 4096 ≤ y) :
    Real.log y ^ 2 ≤ (441 / 400 : ℝ) * Real.sqrt y := by
  have hy0 : 0 < y := by linarith
  have h4096_rp : (4096 : ℝ) ^ (1 / 4 : ℝ) = 8 := by
    have : (4096 : ℝ) = 8 ^ (4 : ℕ) := by norm_num
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlog4096 : Real.log 4096 ≤ (21 / 20 : ℝ) * (4096 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [h4096_rp, show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hlog : Real.log y ≤ (21 / 20 : ℝ) * y ^ (1 / 4 : ℝ) :=
    log_le_rpow_quarter hy0 hy (by norm_num) (by norm_num) hlog4096 (by rw [h4096_rp]; norm_num)
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  calc Real.log y ^ 2 ≤ ((21 / 20 : ℝ) * y ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hl0 hlog 2
    _ = (441 / 400 : ℝ) * (y ^ (1 / 4 : ℝ)) ^ 2 := by ring
    _ = (441 / 400 : ℝ) * Real.sqrt y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]
        norm_num

private lemma log_sq_le_256 {z : ℝ} (hz : 256 ≤ z) :
    Real.log z ^ 2 ≤ (9 / 4 : ℝ) * Real.sqrt z := by
  have hz0 : 0 < z := by linarith
  have h256_rp : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
    have : (256 : ℝ) = 4 ^ (4 : ℕ) := by norm_num
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlog256 : Real.log 256 ≤ (3 / 2 : ℝ) * (256 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [h256_rp, show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hlog : Real.log z ≤ (3 / 2 : ℝ) * z ^ (1 / 4 : ℝ) :=
    log_le_rpow_quarter hz0 hz (by norm_num) (by norm_num) hlog256 (by rw [h256_rp]; norm_num)
  have hl0 : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  calc Real.log z ^ 2 ≤ ((3 / 2 : ℝ) * z ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hl0 hlog 2
    _ = (9 / 4 : ℝ) * (z ^ (1 / 4 : ℝ)) ^ 2 := by ring
    _ = (9 / 4 : ℝ) * Real.sqrt z := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le, Real.sqrt_eq_rpow]
        norm_num

private lemma schoenfeld_psi_ge73 (hRH : RiemannHypothesis) {z : ℝ} (hz : 73.2 ≤ z) :
    Chebyshev.psi z ≤ z + Real.sqrt z * Real.log z ^ 2 / (8 * Real.pi) := by
  by_cases hsm : z ≤ 30000
  · have h := (abs_lt.mp (SchoenfeldRH.schoenfeld_small z hz hsm)).2
    linarith
  · have h := (abs_lt.mp (SchoenfeldRH.schoenfeld_large_of_RH hRH z (le_of_not_ge hsm))).2
    linarith

private lemma prime_powers_tail (hRH : RiemannHypothesis) {x : ℝ} (hx : 16777216 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (116 / 100 : ℝ) * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hy : 4096 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  -- 1. psi(sqrt x) <= (1 + 1/21) * sqrt x
  have h1 : Chebyshev.psi (Real.sqrt x) ≤ (1 + 441 / (400 * 24) : ℝ) * Real.sqrt x := by
    have hψ := schoenfeld_psi_ge73 hRH (z := Real.sqrt x) (by linarith)
    have hl := log_sq_le_4096 hy
    have hprod : Real.sqrt (Real.sqrt x) * Real.log (Real.sqrt x) ^ 2 ≤
        (441 / 400 : ℝ) * Real.sqrt x := by
      calc Real.sqrt (Real.sqrt x) * Real.log (Real.sqrt x) ^ 2
          ≤ Real.sqrt (Real.sqrt x) * ((441 / 400 : ℝ) * Real.sqrt (Real.sqrt x)) := by
            exact mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)
        _ = (441 / 400 : ℝ) * (Real.sqrt (Real.sqrt x) ^ 2) := by ring
        _ = (441 / 400 : ℝ) * Real.sqrt x := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
    have hdiv : Real.sqrt (Real.sqrt x) * Real.log (Real.sqrt x) ^ 2 / (8 * Real.pi) ≤
        (441 / (400 * 24) : ℝ) * Real.sqrt x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg x]
    linarith
  -- 2. psi(x^(1/3)) <= (11/10) * x^(1/3) <= (11/160) * sqrt x
  have hz3_ge : (256 : ℝ) ≤ x ^ (3 : ℝ)⁻¹ := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) hx0.le (by norm_num : (0 : ℝ) < 3)).2
    norm_num; linarith
  have hz6_ge : (16 : ℝ) ≤ x ^ (6 : ℝ)⁻¹ := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) hx0.le (by norm_num : (0 : ℝ) < 6)).2
    norm_num; linarith
  have h3_le : 16 * x ^ (3 : ℝ)⁻¹ ≤ Real.sqrt x := by
    calc 16 * x ^ (3 : ℝ)⁻¹
        ≤ x ^ (6 : ℝ)⁻¹ * x ^ (3 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hz6_ge (by positivity)
      _ = Real.sqrt x := by rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have h2 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤ (11 / 160 : ℝ) * Real.sqrt x := by
    have hψ := schoenfeld_psi_ge73 hRH (z := x ^ (3 : ℝ)⁻¹) (by linarith)
    have hl := log_sq_le_256 hz3_ge
    have hz0 : 0 ≤ x ^ (3 : ℝ)⁻¹ := by positivity
    have hprod : Real.sqrt (x ^ (3 : ℝ)⁻¹) * Real.log (x ^ (3 : ℝ)⁻¹) ^ 2 ≤
        (9 / 4 : ℝ) * x ^ (3 : ℝ)⁻¹ := by
      calc Real.sqrt (x ^ (3 : ℝ)⁻¹) * Real.log (x ^ (3 : ℝ)⁻¹) ^ 2
          ≤ Real.sqrt (x ^ (3 : ℝ)⁻¹) * ((9 / 4 : ℝ) * Real.sqrt (x ^ (3 : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)
        _ = (9 / 4 : ℝ) * (Real.sqrt (x ^ (3 : ℝ)⁻¹) ^ 2) := by ring
        _ = (9 / 4 : ℝ) * x ^ (3 : ℝ)⁻¹ := by rw [Real.sq_sqrt hz0]
    have hdiv : Real.sqrt (x ^ (3 : ℝ)⁻¹) * Real.log (x ^ (3 : ℝ)⁻¹) ^ 2 / (8 * Real.pi) ≤
        (1 / 10 : ℝ) * x ^ (3 : ℝ)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  -- 3. psi(x^(1/5)) <= 6 * x^(1/5) <= (6/146) * sqrt x
  have h5_le : 146 * x ^ (5 : ℝ)⁻¹ ≤ Real.sqrt x := by
    have h10 : (146 : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
      have h10' : (146 : ℝ) ^ (10 : ℝ) ≤ x ^ (3 : ℝ) := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hx3 : (16777216 : ℝ) ^ (3 : ℕ) ≤ x ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hx 3
        norm_num at hx3 ⊢
        linarith
      have hpow : (146 : ℝ) = ((146 : ℝ) ^ (10 : ℝ)) ^ ((10 : ℝ)⁻¹) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      have hxpow : x ^ (3 / 10 : ℝ) = (x ^ (3 : ℝ)) ^ ((10 : ℝ)⁻¹) := by
        rw [← Real.rpow_mul hx0.le]; norm_num
      rw [hpow, hxpow]
      exact Real.rpow_le_rpow (by positivity) h10' (by norm_num)
    calc 146 * x ^ (5 : ℝ)⁻¹
        ≤ x ^ (3 / 10 : ℝ) * x ^ (5 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = Real.sqrt x := by rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have h3 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤ (6 / 146 : ℝ) * Real.sqrt x := by
    have h4 : Real.log 4 + 4 ≤ 6 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    have hψ := Chebyshev.psi_le_const_mul_self (x := x ^ (5 : ℝ)⁻¹) (by positivity)
    have h6 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤ 6 * x ^ (5 : ℝ)⁻¹ :=
      hψ.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
    linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [show x ^ (2 : ℝ)⁻¹ = Real.sqrt x by rw [Real.sqrt_eq_rpow]; norm_num] at hcp
  have hsum : (1 + 441 / (400 * 24) + 11 / 160 + 6 / 146 : ℝ) ≤ 116 / 100 := by norm_num
  nlinarith [Real.sqrt_nonneg x]

private lemma lower_param_2_5 {n : ℕ} (k : ℕ) :
    2 * Real.sqrt (n : ℝ) / 5 - 1 / 2 ≠ 2 * k := by
  intro h
  have hy : 4 * Real.sqrt (n : ℝ) = 20 * (k : ℝ) + 5 := by linarith
  have hsq : (4 * Real.sqrt (n : ℝ)) ^ 2 = (20 * (k : ℝ) + 5) ^ 2 := by rw [hy]
  have h16 : (16 : ℝ) * (n : ℝ) = 16 * (25 * (k : ℝ) ^ 2) + 200 * (k : ℝ) + 25 := by
    have := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith
  have hnat : 16 * n = 400 * k ^ 2 + 200 * k + 25 := by
    have hr : ((16 * n : ℕ) : ℝ) = ((400 * k ^ 2 + 200 * k + 25 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hr
  omega

private noncomputable def Z25 (y : ℝ) : ℝ :=
  Real.log (2 * y / (5 * Real.pi)) ^ 2 / (2 * Real.pi) + 9 / 20

private lemma psi_bounds_tail (hRH : RiemannHypothesis) {n : ℕ} (hn : 16777216 ≤ n) :
    let y := Real.sqrt (n : ℝ)
    |Chebyshev.psi n - n| ≤ (5 / 2 : ℝ) * y + (y + 2) * Z25 y + 7 := by
  intro y
  have hnR : (16777216 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy : 4096 ≤ y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hy0 : 0 < y := by linarith
  have hy2 : y ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  let B := 2 * y / 5
  have hB50 : 50 ≤ B := by dsimp [B]; linarith
  let W := SchoenfeldRH.zeroSumW B
  have hW0 : 0 ≤ W := SchoenfeldRH.zeroSumW_nonneg _
  have hZ : B * W ≤ Z25 y := by
    have h := SchoenfeldRH.zeroSumW_le_of_RH' hRH B hB50
    simpa only [Z25, B, div_div] using h
  have hZ0 : 0 ≤ Z25 y := (mul_nonneg (by linarith) hW0).trans hZ
  have hu := SchoenfeldRH.psi_sub_le_of_RH hRH n (by omega) (B + 1 / 2) (by dsimp [B]; linarith)
  have hl := SchoenfeldRH.sub_psi_le_of_RH hRH n (by omega) (B - 1 / 2) (by dsimp [B]; linarith)
    (lower_param_2_5 (n := n))
  rw [show B + 1 / 2 - 1 / 2 = B by ring] at hu
  rw [show B - 1 / 2 + 1 / 2 = B by ring] at hl
  change Chebyshev.psi n - n ≤ (n : ℝ) / (B + 1 / 2 - 1) + y * ((B + 1 / 2) * W) + 3 at hu
  change (n : ℝ) - Chebyshev.psi n ≤ (n : ℝ) / (B - 1 / 2 + 1) + (y + 1) * ((B - 1 / 2) * W) + 3 at hl
  have hdu : (n : ℝ) / (B + 1 / 2 - 1) ≤ (5 / 2 : ℝ) * y + 4 := by
    rw [div_le_iff₀ (by dsimp [B]; linarith)]
    dsimp [B]; nlinarith
  have hdl : (n : ℝ) / (B - 1 / 2 + 1) ≤ (5 / 2 : ℝ) * y := by
    rw [div_le_iff₀ (by dsimp [B]; linarith)]
    dsimp [B]; nlinarith
  have hwu : y * ((B + 1 / 2) * W) ≤ (y + 2) * Z25 y := by
    have heq : y * ((B + 1 / 2) * W) = (y + 5 / 4) * (B * W) := by dsimp [B]; ring
    rw [heq]
    calc (y + 5 / 4) * (B * W) ≤ (y + 5 / 4) * Z25 y := mul_le_mul_of_nonneg_left hZ (by linarith)
      _ ≤ (y + 2) * Z25 y := mul_le_mul_of_nonneg_right (by linarith) hZ0
  have hwl : (y + 1) * ((B - 1 / 2) * W) ≤ (y + 2) * Z25 y := by
    have hbw : (B - 1 / 2) * W ≤ B * W := by nlinarith
    have : (y + 1) * ((B - 1 / 2) * W) ≤ (y + 1) * (B * W) :=
      mul_le_mul_of_nonneg_left hbw (by linarith)
    have : (y + 1) * (B * W) ≤ (y + 1) * Z25 y := mul_le_mul_of_nonneg_left hZ (by linarith)
    have : (y + 1) * Z25 y ≤ (y + 2) * Z25 y := mul_le_mul_of_nonneg_right (by linarith) hZ0
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma log_five_pi_div_two_ge : (206 / 100 : ℝ) ≤ Real.log (5 * Real.pi / 2) := by
  have hpi := Real.pi_gt_d4
  have h1 : (78537 / 10000 : ℝ) ≤ 5 * Real.pi / 2 := by linarith
  have h2 : Real.log (78537 / 10000 : ℝ) = 3 * Real.log 2 - Real.log ((80000 : ℝ) / 78537) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (80000 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 10000 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have h3 := (dLog_bounds (u := 80000) (v := 78537) (by decide) (by decide)).2
  have h3v : (dLogHi 80000 78537 : ℝ) / (S : ℝ) ≤ (18500000 : ℝ) / (S : ℝ) := by
    have : (dLogHi 80000 78537 : ℝ) ≤ (18500000 : ℝ) := by
      exact_mod_cast (by decide : dLogHi 80000 78537 ≤ 18500000)
    gcongr
  have hlog_le : Real.log (78537 / 10000 : ℝ) ≤ Real.log (5 * Real.pi / 2) :=
    Real.log_le_log (by norm_num) h1
  norm_num [S] at h3 h3v
  linarith [Real.log_two_gt_d9]

private lemma log_5750_ge : (8656 / 1000 : ℝ) ≤ Real.log 5750 := by
  have hid : Real.log (5750 : ℝ) = 12 * Real.log 2 + Real.log ((5750 : ℝ) / 4096) := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have h1 := (dLog_bounds (u := 5750) (v := 4096) (by decide) (by decide)).1
  have h1v : (339000000 : ℝ) / (S : ℝ) ≤ (dLogLo 5750 4096 : ℝ) / (S : ℝ) := by
    have : (339000000 : ℝ) ≤ (dLogLo 5750 4096 : ℝ) := by
      exact_mod_cast (by decide : 339000000 ≤ dLogLo 5750 4096)
    gcongr
  norm_num [S] at h1 h1v
  linarith [Real.log_two_gt_d9]

private lemma tail_algebra_A {y : ℝ} (hy : 4096 ≤ y) :
    (366 / 100 : ℝ) * y + (y + 2) * Z25 y + 8 ≤ y * Real.log y ^ 2 / (2 * Real.pi) := by
  have hy0 : 0 < y := by linarith
  have hL : (8317 / 1000 : ℝ) ≤ Real.log y := by
    have h4096 : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_le_log (by norm_num) hy
    linarith [Real.log_two_gt_d9]
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have hcpi := log_five_pi_div_two_ge
  have hdiff : Real.log (2 * y / (5 * Real.pi)) = Real.log y - Real.log (5 * Real.pi / 2) := by
    rw [show 2 * y / (5 * Real.pi) = y / (5 * Real.pi / 2) by ring,
      Real.log_div hy0.ne' (by positivity)]
  have hpos_arg : 0 ≤ Real.log (2 * y / (5 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsq : Real.log (2 * y / (5 * Real.pi)) ^ 2 ≤ (Real.log y - 206 / 100) ^ 2 := by
    rw [hdiff] at hpos_arg ⊢
    exact pow_le_pow_left₀ hpos_arg (by linarith) 2
  have h2pi_Z : 2 * Real.pi * Z25 y ≤ (Real.log y - 206 / 100) ^ 2 + (9 / 10 : ℝ) * Real.pi := by
    unfold Z25
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have : 2 * Real.pi * (Real.log (2 * y / (5 * Real.pi)) ^ 2 / (2 * Real.pi) + 9 / 20) =
        Real.log (2 * y / (5 * Real.pi)) ^ 2 + (9 / 10 : ℝ) * Real.pi := by
      field_simp [hpi0.ne']; ring
    linarith
  have hlogsq : Real.log y ^ 2 ≤ (35 / 1000 : ℝ) * y / 2 := by
    have h1 := log_sq_le_4096 hy
    have hsqy : 64 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have h2 : 64 * Real.sqrt y ≤ y := by
      nlinarith [Real.sq_sqrt hy0.le, mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr hsqy)]
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h2Z : 2 * (2 * Real.pi * Z25 y) ≤ (35 / 1000 : ℝ) * y + 6 := by
    have : (Real.log y - 206 / 100) ^ 2 ≤ Real.log y ^ 2 := by nlinarith
    nlinarith
  have hmul : (y + 2) * (2 * Real.pi * Z25 y) =
      y * (2 * Real.pi * Z25 y) + 2 * (2 * Real.pi * Z25 y) := by ring
  have hyZ : y * (2 * Real.pi * Z25 y) ≤
      y * ((Real.log y - 206 / 100) ^ 2 + (9 / 10 : ℝ) * Real.pi) :=
    mul_le_mul_of_nonneg_left h2pi_Z hy0.le
  nlinarith

private lemma tail_algebra_B {y : ℝ} (hy : 4096 ≤ y) :
    ((366 / 100 : ℝ) * y + (y + 2) * Z25 y + 8) / (2 * Real.log y) +
      (y + 1 / 1000) / (4 * Real.pi) - 245 ≤ y * Real.log y / (4 * Real.pi) := by
  have hy0 : 0 < y := by linarith
  have hL : (8317 / 1000 : ℝ) ≤ Real.log y := by
    have h4096 : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_le_log (by norm_num) hy
    linarith [Real.log_two_gt_d9]
  have hL0 : 0 < Real.log y := by linarith
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have hcpi := log_five_pi_div_two_ge
  have hdiff : Real.log (2 * y / (5 * Real.pi)) = Real.log y - Real.log (5 * Real.pi / 2) := by
    rw [show 2 * y / (5 * Real.pi) = y / (5 * Real.pi / 2) by ring,
      Real.log_div hy0.ne' (by positivity)]
  have hpos_arg : 0 ≤ Real.log (2 * y / (5 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsq : Real.log (2 * y / (5 * Real.pi)) ^ 2 ≤ (Real.log y - 206 / 100) ^ 2 := by
    rw [hdiff] at hpos_arg ⊢
    exact pow_le_pow_left₀ hpos_arg (by linarith) 2
  have h2pi_Z : 2 * Real.pi * Z25 y ≤ (Real.log y - 206 / 100) ^ 2 + (9 / 10 : ℝ) * Real.pi := by
    unfold Z25
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have : 2 * Real.pi * (Real.log (2 * y / (5 * Real.pi)) ^ 2 / (2 * Real.pi) + 9 / 20) =
        Real.log (2 * y / (5 * Real.pi)) ^ 2 + (9 / 10 : ℝ) * Real.pi := by
      field_simp [hpi0.ne']; ring
    linarith
  have h2Z : 2 * (2 * Real.pi * Z25 y) ≤ (35 / 1000 : ℝ) * y + 6 := by
    have h1 := log_sq_le_4096 hy
    have hsqy : 64 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have h2 : 64 * Real.sqrt y ≤ y := by
      nlinarith [Real.sq_sqrt hy0.le, mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr hsqy)]
    have h3 : Real.log y ^ 2 ≤ (35 / 1000 : ℝ) * y / 2 := by linarith
    have : (Real.log y - 206 / 100) ^ 2 ≤ Real.log y ^ 2 := by nlinarith
    nlinarith
  -- Key global maximum bound: y * (30.11 - 3.12 * log y) <= 3.12 * 5750 = 17940
  have hlog_max : y * ((3011 / 100 : ℝ) - (312 / 100 : ℝ) * Real.log y) ≤ 17940 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hy0 (by norm_num : (0 : ℝ) < 5750))
    rw [Real.log_div hy0.ne' (by norm_num), inv_div] at h1
    have h2 : y * (1 - 5750 / y) ≤ y * (Real.log y - Real.log 5750) :=
      mul_le_mul_of_nonneg_left h1 hy0.le
    have h3 : y * (1 - 5750 / y) = y - 5750 := by field_simp [hy0.ne']
    rw [h3] at h2
    have h5750 := log_5750_ge
    nlinarith
  -- Multiply desired inequality by 4 * pi * log y > 0
  have hscale_pos : 0 < 4 * Real.pi * Real.log y := by positivity
  apply le_of_mul_le_mul_right _ hscale_pos
  have hLHS : (((366 / 100 : ℝ) * y + (y + 2) * Z25 y + 8) / (2 * Real.log y) +
      (y + 1 / 1000) / (4 * Real.pi) - 245) * (4 * Real.pi * Real.log y) =
      2 * Real.pi * ((366 / 100 : ℝ) * y + 8) + y * (2 * Real.pi * Z25 y) +
        2 * (2 * Real.pi * Z25 y) + (y + 1 / 1000) * Real.log y - 980 * Real.pi * Real.log y := by
    field_simp [hL0.ne', Real.pi_ne_zero]; ring
  have hRHS : (y * Real.log y / (4 * Real.pi)) * (4 * Real.pi * Real.log y) = y * Real.log y ^ 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hLHS, hRHS]
  have hyZ : y * (2 * Real.pi * Z25 y) ≤
      y * ((Real.log y - 206 / 100) ^ 2 + (9 / 10 : ℝ) * Real.pi) :=
    mul_le_mul_of_nonneg_left h2pi_Z hy0.le
  nlinarith

private lemma theta_tail_bounds (hRH : RiemannHypothesis) {x : ℝ} (hx : 16777216 ≤ x) :
    let n := ⌊x⌋₊
    let y := Real.sqrt (n : ℝ)
    4096 ≤ y ∧
    |Chebyshev.theta x - x| ≤ (366 / 100 : ℝ) * y + (y + 2) * Z25 y + 8 ∧
    |Chebyshev.theta x - x| ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by
  intro n y
  have hn : 16777216 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnR : (16777216 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hy : 4096 ≤ y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hpsi := psi_bounds_tail hRH hn
  have hpp := prime_powers_tail hRH hnR
  have hθle : Chebyshev.theta (n : ℝ) ≤ Chebyshev.psi (n : ℝ) := Chebyshev.theta_le_psi n
  have hsame : Chebyshev.theta x = Chebyshev.theta (n : ℝ) := Chebyshev.theta_eq_theta_coe_floor x
  have hcore : |Chebyshev.theta x - x| ≤ (366 / 100 : ℝ) * y + (y + 2) * Z25 y + 8 := by
    rw [hsame, abs_le]
    obtain ⟨hl, hu⟩ := abs_le.mp hpsi
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    constructor <;> linarith
  refine ⟨hy, hcore, ?_⟩
  have hA := tail_algebra_A hy
  have hlog_eq : 2 * Real.log y = Real.log (n : ℝ) := by
    dsimp [y]; rw [Real.log_sqrt (Nat.cast_nonneg n)]; ring
  have hlog_le : 2 * Real.log y ≤ Real.log x := by
    rw [hlog_eq]; exact Real.log_le_log (by linarith) hnx
  have hlog_nn : 0 ≤ 2 * Real.log y := by
    rw [hlog_eq]; exact Real.log_nonneg (by linarith)
  have hsq_le : 4 * Real.log y ^ 2 ≤ Real.log x ^ 2 := by
    calc 4 * Real.log y ^ 2 = (2 * Real.log y) ^ 2 := by ring
      _ ≤ Real.log x ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
  have hsqrt_le : y ≤ Real.sqrt x := Real.sqrt_le_sqrt hnx
  calc |Chebyshev.theta x - x|
      ≤ y * Real.log y ^ 2 / (2 * Real.pi) := hcore.trans hA
    _ = y * (4 * Real.log y ^ 2) / (8 * Real.pi) := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by gcongr

private lemma tail_schoenfeld (hRH : RiemannHypothesis)
    (hanchor : |adjusted 16777216| ≤ 80) :
    ∀ x : ℝ, 16777216 ≤ x → |discrepancy x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi) := by
  intro x hx
  have hinc := adjusted_increment (a := 16777216) (b := x) (K := 1 / (8 * Real.pi))
    (by norm_num) hx (fun t ht => by
      have h := (theta_tail_bounds hRH ht.1).2.2
      convert h using 1; ring)
  have hsqrt_base : Real.sqrt (16777216 : ℝ) = 4096 := by
    rw [show (16777216 : ℝ) = 4096 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt_base] at hinc
  have h2K : 2 * (1 / (8 * Real.pi)) = 1 / (4 * Real.pi) := by ring
  rw [h2K] at hinc
  have hadj_x : |adjusted x| ≤ Real.sqrt x / (4 * Real.pi) - 245 := by
    have htri : |adjusted x| ≤ |adjusted x - adjusted 16777216| + |adjusted 16777216| := by
      simpa only [sub_add_cancel] using abs_add_le (adjusted x - adjusted 16777216) (adjusted 16777216)
    have h4096_pi : (325 : ℝ) ≤ 4096 / (4 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.pi_lt_d4]
    have hexp : 1 / (4 * Real.pi) * (Real.sqrt x - 4096) =
        Real.sqrt x / (4 * Real.pi) - 4096 / (4 * Real.pi) := by ring
    linarith
  obtain ⟨hy, hcore, _⟩ := theta_tail_bounds hRH hx
  set n := ⌊x⌋₊
  set y := Real.sqrt (n : ℝ)
  have hn : 16777216 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnR : (16777216 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog_eq : 2 * Real.log y = Real.log (n : ℝ) := by
    dsimp [y]; rw [Real.log_sqrt (Nat.cast_nonneg n)]; ring
  have hlog_le : 2 * Real.log y ≤ Real.log x := by
    rw [hlog_eq]; exact Real.log_le_log (by linarith) hnx
  have hlog_pos : 0 < 2 * Real.log y := by
    rw [hlog_eq]; exact Real.log_pos (by linarith)
  have hsqrt_le : y ≤ Real.sqrt x := Real.sqrt_le_sqrt hnx
  have hsqrt_diff : Real.sqrt x ≤ y + 1 / 1000 := by
    have hy2 : y ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg x]
  have hend : |endpoint x| ≤ ((366 / 100 : ℝ) * y + (y + 2) * Z25 y + 8) / (2 * Real.log y) := by
    have hZ0 : 0 ≤ Z25 y := by unfold Z25; positivity
    unfold endpoint
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hlog_pos hlog_le)]
    exact div_le_div₀ (by positivity) hcore hlog_pos hlog_le
  have hdisc_le : |discrepancy x| ≤ |adjusted x| + |endpoint x| := by
    simpa only [adjusted, sub_add_cancel] using abs_add_le (adjusted x) (endpoint x)
  have hadj_x' : |adjusted x| ≤ (y + 1 / 1000) / (4 * Real.pi) - 245 := by
    have : Real.sqrt x / (4 * Real.pi) ≤ (y + 1 / 1000) / (4 * Real.pi) :=
      div_le_div_of_nonneg_right hsqrt_diff (by positivity)
    linarith
  have hB := tail_algebra_B hy
  have htarget : y * Real.log y / (4 * Real.pi) ≤ Real.sqrt x * Real.log x / (8 * Real.pi) := by
    have heq : y * Real.log y / (4 * Real.pi) = y * (2 * Real.log y) / (8 * Real.pi) := by ring
    rw [heq]
    gcongr
  linarith

end SchoenfeldPiAssembly

theorem Conjectures.Goldbach.RhSchoenfeldPiAssembly : ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)); ∀ x : ℝ, 2657 ≤ x → |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2)| ≤ Real.sqrt x * Real.log x / (8 * Real.pi)) := by
  intro hGRH
  dsimp only
  have hRH : RiemannHypothesis := by
    apply SchoenfeldPiAssembly.rh_of_half_plane
    intro s hs hs1
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1))
  obtain ⟨hfin, hanchor⟩ := SchoenfeldPiAssembly.finite_range_and_anchor
  have htail := SchoenfeldPiAssembly.tail_schoenfeld hRH hanchor
  intro x hx
  have hcard : (((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.primesLE_card_eq_primeCounting ⌊x⌋₊
  change |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) -
      ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + SchoenfeldPiAssembly.li2Val)| ≤ _
  rw [hcard]
  change |SchoenfeldPiAssembly.discrepancy x| ≤ _
  by_cases hle : x ≤ 16777216
  · exact hfin x hx hle
  · exact htail x (le_of_not_ge hle)
