import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-!
# An odd prime anchor just below `x` under RH

Under the Riemann hypothesis, for every real `x` with `10^12 < x < 1.1 * 10^18` there is an odd
prime `p ≤ x` with `x - p ≤ √x ((log x)^2 / 12 + 17)`.

Method.  Put `H = √x ((log x)^2 / 12 + 17)` and `y = x - H`.  Schoenfeld's bound for `ψ`
(`Conjectures.Goldbach.RhSchoenfeldPsi`) together with the prime-power correction
`0 ≤ ψ - θ` (`Conjectures.Goldbach.ExplicitPsiSubTheta`) gives, for `z ≥ 73.2`,
`|θ(z) - z| ≤ √z (log z)^2 / (8π) + (log 4) √z + 2 z^(1/3) log z`;
this is the two-line combination of the two cited results, adapted from
`Conjectures.Goldbach.RhThetaBound` (`rh_theta_bound`).  Applying it at `x` and at `y` and
using the monotonicity of `√·`, `log` and `z ↦ z^(1/3)` on `[y, x]`, the sum of the two errors is
at most `√x (log x)^2 / (4π) + 2 (log 4) √x + 4 x^(1/3) log x`, which is strictly below `H`
because `π > 3`, `log 4 < 1.39`, `log x ≤ 42` (as `x ≤ 2^60`) and `x^(1/3) ≤ √x / 100`
(as `x ≥ 10^12`).  Hence `θ(x) - θ(y) > 0`, so some prime `p` satisfies `⌊y⌋ < p ≤ ⌊x⌋`;
then `p ≤ x`, `x - p < H`, and `p > y ≥ 73.2 > 2` makes `p` odd.

Quantifiers: `RiemannHypothesis` is the Mathlib statement; the proof is uniform in `x2` on the
whole open interval, with no case split on inputs.
-/


open scoped BigOperators

namespace Conjectures.Cuts.Taskc3a0d32cd777e2de393c1312_aux

lemma rh_halfplane (h : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hzero
  have hn : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have h1 := congrArg Complex.re hn
    have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp at h1
    linarith
  have hre := h s hzero hn hs1
  linarith

lemma theta_bound (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (x : ℝ) (hx : (73.2 : ℝ) ≤ x) :
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  have hψ := Conjectures.Goldbach.RhSchoenfeldPsi hRH x hx
  have hθ := Conjectures.Goldbach.ExplicitPsiSubTheta x (by linarith)
  dsimp only at hθ
  have hdiff : |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)| ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    rw [abs_of_nonpos]
    · linarith [hθ.2]
    · linarith [hθ.1]
  have htri := abs_sub_le
    ((∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)))
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)) x
  linarith

end Conjectures.Cuts.Taskc3a0d32cd777e2de393c1312_aux

open Conjectures.Cuts.Taskc3a0d32cd777e2de393c1312_aux

theorem Conjectures.Cuts.Taskc3a0d32cd777e2de393c1312 :
    RiemannHypothesis → ∀ (x2 : ℝ), (1000000000000 : ℝ) < x2 → x2 < (1100000000000000000 : ℝ) → ∃ (x5 : ℕ), Nat.Prime x5 ∧ Odd x5 ∧ ↑x5 ≤ x2 ∧ x2 - ↑x5 ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / (12 : ℝ) + (17 : ℝ)) := by
  intro hRH x hx1 hx2
  have hRH' := rh_halfplane hRH
  set L : ℝ := Real.log x
  set s : ℝ := Real.sqrt x
  set t : ℝ := x ^ (1 / 3 : ℝ)
  set H : ℝ := s * (L ^ 2 / 12 + 17)
  set y : ℝ := x - H
  -- basic positivity and size facts
  have hxpos : 0 < x := by linarith
  have hspos : 0 < s := Real.sqrt_pos.mpr hxpos
  have hs0 : 0 ≤ s := hspos.le
  have hss : s * s = x := Real.mul_self_sqrt hxpos.le
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLhi : L ≤ 42 := by
    have hpow : x ≤ (2 : ℝ) ^ (60 : ℕ) := by
      have hnum : (1100000000000000000 : ℝ) ≤ (2 : ℝ) ^ (60 : ℕ) := by norm_num
      linarith
    have hlog : Real.log x ≤ (60 : ℝ) * Real.log 2 := by
      calc Real.log x ≤ Real.log ((2 : ℝ) ^ (60 : ℕ)) := Real.log_le_log hxpos hpow
        _ = (60 : ℝ) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : (60 : ℝ) * Real.log 2 ≤ 60 * 0.6932 :=
      mul_le_mul_of_nonneg_left (le_of_lt (by linarith [Real.log_two_lt_d9])) (by norm_num)
    dsimp [L]
    linarith
  have hL2 : L ^ 2 ≤ 1764 := by nlinarith
  have ht0 : 0 ≤ t := Real.rpow_nonneg hxpos.le _
  have ht : t ≤ s / 100 := by
    have h6 : (100 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
      have hx12 : (10 ^ 12 : ℝ) ≤ x := by linarith
      have hmono : ((10 ^ 12 : ℝ)) ^ (1 / 6 : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hx12 (by norm_num)
      have hev : ((10 ^ 12 : ℝ)) ^ (1 / 6 : ℝ) = 100 := by
        have h1 : (10 ^ 12 : ℝ) = (10 : ℝ) ^ ((12 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
        rw [h1, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hsplit : t = x ^ (1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) := by
      dsimp [t]
      rw [← Real.rpow_sub hxpos]
      norm_num
    have hs_eq : s = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    rw [hsplit, hs_eq]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) (by norm_num) h6
  have hH0 : 0 ≤ H := by
    have : 0 ≤ L ^ 2 / 12 + 17 := by positivity
    exact mul_nonneg hs0 this
  have hHle : H ≤ 164 * s := by
    have h1 : L ^ 2 / 12 + 17 ≤ 164 := by linarith
    calc H = s * (L ^ 2 / 12 + 17) := rfl
      _ ≤ s * 164 := mul_le_mul_of_nonneg_left h1 hs0
      _ = 164 * s := by ring
  have hs1e6 : (10 ^ 6 : ℝ) ≤ s := by
    have hmono : Real.sqrt (10 ^ 12 : ℝ) ≤ s := Real.sqrt_le_sqrt (by linarith : (10 ^ 12 : ℝ) ≤ x)
    have hev : Real.sqrt (10 ^ 12 : ℝ) = 10 ^ 6 := by
      rw [show (10 ^ 12 : ℝ) = (10 ^ 6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hev] at hmono
    exact hmono
  have hy1 : (73.2 : ℝ) ≤ y := by
    have hkey : (10 ^ 6 : ℝ) * (10 ^ 6 - 164) ≤ s * (s - 164) :=
      mul_le_mul hs1e6 (by linarith : (10 ^ 6 - 164 : ℝ) ≤ s - 164)
        (by linarith : (0 : ℝ) ≤ 10 ^ 6 - 164) hs0
    have hstep : x - 164 * s ≤ y := by linarith [hHle]
    have hrel : s * (s - 164) = x - 164 * s := by linear_combination hss
    linarith
  have hy_pos : 0 < y := by linarith
  have hy_le : y ≤ x := by linarith
  have hly0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hly : Real.log y ≤ L := Real.log_le_log hy_pos hy_le
  have hsy : Real.sqrt y ≤ s := Real.sqrt_le_sqrt hy_le
  have hty : y ^ (1 / 3 : ℝ) ≤ t := Real.rpow_le_rpow hy_pos.le hy_le (by norm_num)
  -- the error terms at y are bounded by those at x
  have hEy : Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt y +
      2 * y ^ (1 / 3 : ℝ) * Real.log y ≤
      s * L ^ 2 / (8 * Real.pi) + Real.log 4 * s + 2 * t * L := by
    have h1 : Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) ≤ s * L ^ 2 / (8 * Real.pi) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hsy (by nlinarith [hly, hly0]) (sq_nonneg _) hs0
    have h2 : Real.log 4 * Real.sqrt y ≤ Real.log 4 * s :=
      mul_le_mul_of_nonneg_left hsy (Real.log_nonneg (by norm_num))
    have h3 : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 2 * t * L :=
      mul_le_mul (by linarith) hly hly0 (by positivity)
    linarith
  -- the doubled error is strictly below the window length
  have hlog4 : Real.log 4 ≤ 1.39 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have h2 : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
    linarith
  have hsum : 2 * (s * L ^ 2 / (8 * Real.pi) + Real.log 4 * s + 2 * t * L) < H := by
    have hA : 2 * (s * L ^ 2 / (8 * Real.pi)) ≤ s * L ^ 2 / 12 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hc : (2 : ℝ) / (8 * Real.pi) ≤ 1 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hSL : 0 ≤ s * L ^ 2 := by positivity
      calc 2 * (s * L ^ 2 / (8 * Real.pi)) = (s * L ^ 2) * (2 / (8 * Real.pi)) := by ring
        _ ≤ (s * L ^ 2) * (1 / 12) := mul_le_mul_of_nonneg_left hc hSL
        _ = s * L ^ 2 / 12 := by ring
    have hB : 2 * (Real.log 4 * s) ≤ 2.78 * s := by
      have := mul_le_mul_of_nonneg_right hlog4 hs0
      linarith
    have hC : 2 * (2 * t * L) ≤ 1.68 * s := by
      have h1 : t * L ≤ (s / 100) * L := mul_le_mul_of_nonneg_right ht hL0
      have h2 : (s / 100) * L ≤ (s / 100) * 42 :=
        mul_le_mul_of_nonneg_left hLhi (by positivity)
      linarith
    have hH' : H = s * L ^ 2 / 12 + 17 * s := by dsimp [H]; ring
    linarith
  -- the theta difference is positive, so a prime sits in the window
  have hpos : 0 < (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)) := by
    have hxb := theta_bound hRH' x (by linarith)
    have hyb := theta_bound hRH' y hy1
    have hxb' : |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - x| ≤
        s * L ^ 2 / (8 * Real.pi) + Real.log 4 * s + 2 * t * L := hxb
    rcases abs_le.mp hxb' with ⟨hxb1, _⟩
    rcases abs_le.mp hyb with ⟨_, hyb2⟩
    have hH'' : H = x - y := by dsimp [y]; ring
    linarith
  have hfloor : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hy_le
  have hex : ∃ p : ℕ, Nat.Prime p ∧ ⌊y⌋₊ < p ∧ p ≤ ⌊x⌋₊ := by
    by_contra h
    push Not at h
    have hA : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
      by_contra hgt
      have hlt : ⌊x⌋₊ < p := h p hp.2 (Nat.lt_of_not_ge hgt)
      omega
    have hB : (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.1.1, le_trans hp.1.2 hfloor⟩, hp.2⟩
    have heq : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime :=
      Finset.Subset.antisymm hA hB
    rw [heq] at hpos
    linarith
  obtain ⟨p, hp, hpy, hpx⟩ := hex
  have hpy' : y < (p : ℝ) := by
    have h1 : (⌊y⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpy
    linarith [Nat.lt_floor_add_one y]
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · have hne : p ≠ 2 := by
      intro h
      have : (p : ℝ) = 2 := by exact_mod_cast h
      linarith
    exact hp.odd_of_ne_two hne
  · have h1 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hpx
    linarith [Nat.floor_le hxpos.le]
  · have hy : y = x - H := rfl
    linarith
