import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/- Partial summation follows Mathlib's Chebyshev.primeCounting_eq_theta_div_log_add_integral
and the project's Apache-2.0 Conjectures.Goldbach.AbelThetaToPiLi.
The estimates below anchor the discrepancy at x=30000. -/
open Real MeasureTheory Chebyshev

theorem Conjectures.Cuts.Cute41fccb06081c1a153c5c967
    (hsmall : let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)); ∀ x : ℝ, 2657 ≤ x → x ≤ 10 ^ 6 → |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2)| ≤ Real.sqrt x * Real.log x / (8 * Real.pi))
    (hmid : ∀ x : ℝ, 30000 ≤ x → x ≤ 10^10 → |Chebyshev.theta x-x| ≤ 3.9252 * Real.sqrt x)
    (hlarge : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℝ, 10^10 ≤ x → |Chebyshev.theta x-x| ≤ Real.sqrt x * ((Real.log x)^2 - 2 * Real.log x) / (8*Real.pi)) : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)); ∀ x : ℝ, 2657 ≤ x → |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2)| ≤ Real.sqrt x * Real.log x / (8 * Real.pi) := by
  let discrepancy (L x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊ - ((∫ t in (2:ℝ)..x, 1 / log t) + L)
  let endpoint (x : ℝ) : ℝ := (θ x - x) / log x
  let adjusted (L x : ℝ) : ℝ := discrepancy L x - endpoint x

  have increment {a b K L : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
      (hbound : ∀ t ∈ Set.Icc a b, |θ t - t| ≤ K * √t * (log t)^2) :
      |adjusted L b - adjusted L a| ≤ 2 * K * (√b - √a) := by
    let u (t : ℝ) := 1 / log t
    let v (t : ℝ) := 1 / log t ^ 2
    let w (t : ℝ) := θ t / (t * log t^2)
    have hu (z : ℝ) (hz : 2 ≤ z) : IntervalIntegrable u volume 2 z := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hz]
      intro t ht
      exact (continuousAt_const.div (Real.continuousAt_log (by linarith [ht.1]))
        (Real.log_pos (by linarith [ht.1])).ne').continuousWithinAt
    have hw (z : ℝ) (hz : 2 ≤ z) : IntervalIntegrable w volume 2 z :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hz).mpr (integrableOn_theta_div_id_mul_log_sq _)
    have hb := ha.trans hab
    have hv : IntervalIntegrable v volume a b :=
      intervalIntegrable_one_div_log_sq (by linarith) (by linarith)
    have hwb := (hw a ha).symm.trans (hw b hb)
    have huab := (hu a ha).symm.trans (hu b hb)
    have hder : ∫ t in a..b, u t - v t = b / log b - a / log a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x / log x) _ (huab.sub hv)
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have htL := (Real.log_pos (show 1 < t by linarith [ht.1])).ne'
      convert (hasDerivAt_id' t).div (Real.hasDerivAt_log ht0.ne') htL using 1
      dsimp [u,v]
      field_simp
    rw [intervalIntegral.integral_sub huab hv] at hder
    have hc (z : ℝ) (hz : 2 ≤ z) : (Nat.primeCounting ⌊z⌋₊ : ℝ) =
        θ z / log z + ∫ t in (2:ℝ)..z, w t := primeCounting_eq_theta_div_log_add_integral hz
    have hid : adjusted L b - adjusted L a = ∫ t in a..b, w t - v t := by
      change ((Nat.primeCounting ⌊b⌋₊ : ℝ) - ((∫ t in (2:ℝ)..b, u t) + L) - (θ b-b)/log b) -
        ((Nat.primeCounting ⌊a⌋₊ : ℝ) - ((∫ t in (2:ℝ)..a, u t) + L) - (θ a-a)/log a) = _
      rw [hc a ha, hc b hb, sub_div, sub_div, intervalIntegral.integral_sub hwb hv]
      linarith only [hder, intervalIntegral.integral_add_adjacent_intervals (hu a ha) huab,
        intervalIntegral.integral_add_adjacent_intervals (hw a ha) hwb]
    have hk : IntervalIntegrable (fun t : ℝ => K / √t) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.div Real.continuous_sqrt.continuousOn
        (fun t ht => (Real.sqrt_pos.2 (by linarith [ht.1])).ne')
    have hval : (∫ t in a..b, K / √t) = 2*K*(√b-√a) := by
      rw [mul_sub]
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => 2*K*√t) _ hk
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      convert (Real.hasDerivAt_sqrt ht0.ne').const_mul (2*K) using 1
      ring
    rw [hid, ←hval, ←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hab _ hk
    apply Filter.Eventually.of_forall
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htL := Real.log_pos (show 1 < t by linarith [ht.1])
    have hs := Real.sqrt_pos.2 ht0
    have hsq := Real.sq_sqrt ht0.le
    have heq : w t-v t = (θ t-t)/(t*log t^2) := by dsimp [w,v]; field_simp
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (mul_pos ht0 (sq_pos_of_pos htL))]
    apply (div_le_div_of_nonneg_right (hbound t ⟨ht.1.le,ht.2⟩) (by positivity)).trans
    apply le_of_eq
    field_simp
    linear_combination K * hsq


  have log_bounds_anchor : 10.25 ≤ log 30000 ∧ log 30000 ≤ 11 := by
    have hlo := Real.log_le_log (show (0 : ℝ) < 2^15 by norm_num)
      (show (2:ℝ)^15 ≤ 30000*1.1 by norm_num)
    rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at hlo
    have hup := Real.log_le_log (show (0:ℝ) < 30000 by norm_num) (show (30000:ℝ) ≤ 2^15 by norm_num)
    rw [Real.log_pow] at hup
    norm_num at hlo hup
    constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,
      Real.log_le_sub_one_of_pos (show (0:ℝ)<1.1 by norm_num)]

  have log_bounds_million {x : ℝ} (hx : 10^6 ≤ x) : 13.5 ≤ log x := by
    have hlo := Real.log_le_log (show (0:ℝ) < 2^20 by norm_num)
      (show (2:ℝ)^20 ≤ x*1.1 by linarith)
    rw [Real.log_pow,Real.log_mul (by linarith) (by norm_num)] at hlo
    norm_num at hlo
    linarith [Real.log_two_gt_d9,Real.log_le_sub_one_of_pos (show (0:ℝ)<1.1 by norm_num)]

  have from_ranges (L : ℝ)
      (hsmall : ∀ x : ℝ, 2657 ≤ x → x ≤ 10^6 → |discrepancy L x| ≤ √x * log x /(8*π))
      (hmid : ∀ x : ℝ, 30000 ≤ x → x ≤ 10^10 → |θ x-x| ≤ 3.9252 * √x)
      (hlarge : ∀ x : ℝ, 10^10 ≤ x → |θ x-x| ≤ √x * ((log x)^2 - 2 * log x)/(8*π)) :
      ∀ x : ℝ, 2657 ≤ x → |discrepancy L x| ≤ √x * log x /(8*π) := by
    let p : ℝ := 1 /(8*π)
    have hp : 0.0395 ≤ p ∧ p ≤ 0.04 := by
      dsimp [p]
      constructor
      · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d4]
      · rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_d4]
    have hp0 : 0 < p := by linarith [hp.1]
    have hs0 : 0 < √(30000:ℝ) := by positivity
    have hs1 : √(30000:ℝ) ≤ 174 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    obtain ⟨ha1,ha2⟩ := log_bounds_anchor
    have hat : |adjusted L 30000| ≤ 150 := by
      apply (abs_sub ..).trans
      have hcount := hsmall 30000 (by norm_num) (by norm_num)
      have hcount' : |discrepancy L 30000| ≤ 77 := by
        calc _ ≤ p * √30000 * log 30000 := hcount.trans_eq (by dsimp [p]; ring)
             _ ≤ 0.04 * 174 * 11 := by gcongr; linarith
             _ ≤ _ := by norm_num
      have htheta := hmid 30000 le_rfl (by norm_num)
      have ht : |endpoint 30000| ≤ 70 := by
        dsimp only [endpoint]
        rw [abs_div, abs_of_pos (show 0 < log 30000 by linarith), div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hmiddle {b : ℝ} (hb1 : 30000 ≤ b) (hb2 : b ≤ 10^10) :
        |adjusted L b| ≤ 150 + 0.076 * √b := by
      have h := increment (K:=0.038) (L:=L) (show (2:ℝ) ≤ 30000 by norm_num) hb1 (by
        intro t ht
        have hlog := ha1.trans (Real.log_le_log (by norm_num) ht.1)
        have hsq : (10.25:ℝ)^2 ≤ (log t)^2 := pow_le_pow_left₀ (by norm_num) hlog 2
        apply (hmid t ht.1 (ht.2.trans hb2)).trans
        calc 3.9252 * √t ≤ (0.038 * (log t)^2) * √t :=
               mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
             _ = _ := by ring)
      calc _ ≤ |adjusted L b - adjusted L 30000| + |adjusted L 30000| := by
               simpa only [sub_add_cancel] using abs_add_le (adjusted L b-adjusted L 30000) (adjusted L 30000)
           _ ≤ _ := by linarith
    have total (t : ℝ) : |discrepancy L t| ≤ |adjusted L t| + |endpoint t| := by
      simpa only [adjusted, sub_add_cancel] using abs_add_le (adjusted L t) (endpoint t)
    intro x hx
    by_cases hlo : x ≤ 10^6
    · exact hsmall x hx hlo
    have hm : 10^6 ≤ x := le_of_not_ge hlo
    have hl := log_bounds_million hm
    have hl0 : 0 < log x := by linarith
    have hs : 1000 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
    have htar : √x * log x /(8*π) = p*√x*log x := by dsimp [p]; ring
    rw [htar]
    by_cases hmo : x ≤ 10^10
    · have hθ := hmid x (by linarith) hmo
      have he : |endpoint x| ≤ 0.292 * √x := by
        dsimp only [endpoint]
        rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
        nlinarith [mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg x)]
      calc _ ≤ |adjusted L x| + |endpoint x| := total x
           _ ≤ 0.532 * √x := by linarith [hmiddle (b:=x) (by linarith) hmo]
           _ ≤ (0.0395 * 13.5) * √x := by gcongr; norm_num
           _ ≤ (p * log x) * √x := by gcongr; linarith
           _ = _ := by ring
    have hb : 10^10 ≤ x := le_of_not_ge hmo
    have hbase : |adjusted L (10^10)| ≤ 2*p*√(10^10) := by
      have he : √((10:ℝ)^10) = 100000 := by norm_num
      have h := hmiddle (b:=10^10) (by norm_num) le_rfl
      rw [he] at h ⊢
      exact h.trans (by nlinarith only [hp.1])
    have hdiff := increment (K:=p) (L:=L) (show (2:ℝ) ≤ 10^10 by norm_num) hb (by
      intro t ht
      have ht0 : 1 ≤ t := by linarith [ht.1]
      have hLt := Real.log_nonneg ht0
      apply (hlarge t ht.1).trans
      calc _ = p * √t * ((log t)^2 - 2*log t) := by dsimp [p]; ring
           _ ≤ _ := by gcongr; linarith)
    have hD : |adjusted L x| ≤ 2*p*√x := by
      have htri := abs_add_le (adjusted L x-adjusted L (10^10)) (adjusted L (10^10))
      rw [sub_add_cancel] at htri
      linarith only [htri,hbase, hdiff]
    have he : |endpoint x| ≤ p * √x * (log x - 2) := by
      dsimp only [endpoint]
      rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
      apply (hlarge x hb).trans_eq
      dsimp [p]
      ring
    linarith only [total x,hD,he]
  intro hgrh
  dsimp only
  have hid (x : ℝ) : (((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ)
      = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.primesLE_card_eq_primeCounting ⌊x⌋₊
  simp_rw [hid] at hsmall ⊢
  exact from_ranges _ hsmall hmid (hlarge hgrh)
