import Mathlib
import Conjectures.Goldbach.ContinuousParseval

open Finset MeasureTheory Filter

namespace SqrtBandOddSavings

private noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

private noncomputable def weight (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
private noncomputable def oddWeight (k : ℕ) : ℝ := if k = 2 then 0 else weight k

private noncomputable def series (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n+1), (oddWeight k : ℂ) * phase ((k : ℝ)*t)

private noncomputable def oddPairs (n : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ ((range (n+1)).product (range (n+1))).filter
    (fun p => Odd ((p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ))),
    ((weight p.1 * weight p.2 : ℝ) : ℂ) *
      phase (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ))*t)

private theorem factor (n : ℕ) (hn : 2 ≤ n) (he : Even n) (t : ℝ) :
    oddPairs n t = (2 * (Real.log 2 : ℂ)) * phase ((2 - (n : ℝ))*t) * series n t := by
  classical
  let f := fun k : ℕ => (oddWeight k : ℂ) * phase ((k : ℝ)*t)
  let c := (Real.log 2 : ℂ) * phase ((2 - (n : ℝ))*t)
  obtain ⟨m, hm⟩ := he
  have row (k l : ℕ) :
      (if Odd ((k : ℤ) + (l : ℤ) - (n : ℤ)) then
        ((weight k * weight l : ℝ) : ℂ) * phase (((k : ℝ)+(l : ℝ)-(n : ℝ))*t) else 0) =
      (if k = 2 then c * f l else 0) + (if l = 2 then c * f k else 0) := by
    have hf2 : f 2 = 0 := by simp [f, oddWeight]
    by_cases hk : k.Prime <;> by_cases hl : l.Prime
    · rcases hk.eq_two_or_odd with rfl | hkmod <;> rcases hl.eq_two_or_odd with rfl | hlmod
      · have hh : ¬ Odd ((2 : ℤ) + 2 - n) := by rintro ⟨z,hz⟩; omega
        norm_num at hh
        simp [hh, hf2]
      · have hl2 : l ≠ 2 := by omega
        have hh : Odd ((2 : ℤ) + l - n) := ⟨(2 + (l : ℤ) - n) / 2, by omega⟩
        have ht : ((2 : ℝ)+l-n)*t = (2-(n:ℝ))*t + (l:ℝ)*t := by ring
        simp [hh, hl2, c, f, oddWeight, weight, hl, Nat.prime_two, ht, phase_add]
        ring
      · have hk2 : k ≠ 2 := by omega
        have hh : Odd ((k : ℤ) + 2 - n) := ⟨((k : ℤ) + 2 - n) / 2, by omega⟩
        have ht : ((k : ℝ)+2-n)*t = (2-(n:ℝ))*t + (k:ℝ)*t := by ring
        simp [hh, hk2, c, f, oddWeight, weight, hk, Nat.prime_two, ht, phase_add]
        ring
      · have hh : ¬Odd ((k : ℤ) + l - n) := by rintro ⟨z,hz⟩; omega
        have hk2 : k ≠ 2 := by omega
        have hl2 : l ≠ 2 := by omega
        simp [hh, hk2, hl2]
    · have hl2 : l ≠ 2 := fun h => hl (h ▸ Nat.prime_two)
      simp [f, oddWeight, weight, hl, hl2]
    · have hk2 : k ≠ 2 := fun h => hk (h ▸ Nat.prime_two)
      simp [f, oddWeight, weight, hk, hk2]
    · have hl2 : l ≠ 2 := fun h => hl (h ▸ Nat.prime_two)
      have hk2 : k ≠ 2 := fun h => hk (h ▸ Nat.prime_two)
      simp [weight, hk, hl, hk2, hl2]
  have h2 : 2 ∈ range (n+1) := mem_range.mpr (by omega)
  unfold oddPairs
  rw [sum_filter]
  change (∑ p ∈ (range (n+1)) ×ˢ (range (n+1)), _) = _
  rw [sum_product]
  simp_rw [row, sum_add_distrib]
  simp [Finset.sum_ite_irrel, h2, ← Finset.mul_sum, f, c, series]
  ring

private theorem norm_bound (n : ℕ) (hn : 2 ≤ n) (he : Even n) (M : Set ℝ) :
    ‖∫ t in (0 : ℝ)..1, M.indicator (oddPairs n) t‖ ≤
      2 * Real.log 2 * (Real.sqrt (n+1) * Real.log n) := by
  let a : ℝ := ∫ t in (0 : ℝ)..1, ‖series n t‖
  have hcont : Continuous (series n) := by unfold series phase; fun_prop
  have h2log : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg _
  have hparse : (∫ t in (0 : ℝ)..1, ‖series n t‖^2) = ∑ k ∈ range (n+1), (oddWeight k)^2 :=
    Conjectures.Goldbach.ContinuousParseval n oddWeight
  have henergy : (∫ t in (0 : ℝ)..1, ‖series n t‖^2) ≤ ((n : ℝ)+1)*(Real.log n)^2 := by
    rw [hparse]
    calc
      _ ≤ ∑ _k ∈ range (n+1), (Real.log n)^2 := by
        apply sum_le_sum
        intro k hk
        have hk' := mem_range.mp hk
        unfold oddWeight weight
        split_ifs with _ hprime
        · simpa using sq_nonneg (Real.log (n : ℝ))
        · exact pow_le_pow_left₀ (Real.log_natCast_nonneg _) (Real.log_le_log
            (by exact_mod_cast hprime.pos) (by exact_mod_cast (show k ≤ n by omega))) _
        · simpa using sq_nonneg (Real.log (n : ℝ))
      _ = _ := by simp [nsmul_eq_mul]
  have hint : IntervalIntegrable (fun t => ‖series n t‖) volume 0 1 := hcont.norm.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => ‖series n t‖^2) volume 0 1 := (hcont.norm.pow 2).intervalIntegrable _ _
  have hcs : a^2 ≤ ∫ t in (0 : ℝ)..1, ‖series n t‖^2 := by
    have H := intervalIntegral.integral_nonneg (μ := volume) (a:=0) (b:=1) (by norm_num)
      (f := fun t => ‖series n t‖^2 - (2*a)*‖series n t‖ + a^2)
      (fun t _ => by nlinarith [sq_nonneg (‖series n t‖ - a)])
    rw [intervalIntegral.integral_add (hint2.sub (hint.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hint2 (hint.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at H
    simp only [sub_zero, one_smul] at H
    change 0 ≤ _ - 2*a*a + a^2 at H
    linarith
  have hroot : a ≤ Real.sqrt ((n:ℝ)+1) * Real.log n := by
    have hh := hcs.trans henergy
    have hs := Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
    have hpos : 0 ≤ Real.sqrt ((n:ℝ)+1) * Real.log n := mul_nonneg (Real.sqrt_nonneg _) hlog
    have hh' : a^2 ≤ (Real.sqrt ((n:ℝ)+1) * Real.log n)^2 := by rwa [mul_pow, hs]
    nlinarith
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (2 * Real.log 2) * ‖series n t‖ := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ (hint.const_mul _)
      apply Filter.Eventually.of_forall
      intro t _
      by_cases ht : t ∈ M
      · rw [Set.indicator_of_mem ht, factor n hn he, norm_mul, norm_mul, norm_mul, norm_phase]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2log, mul_one, Complex.norm_ofNat]
      · rw [Set.indicator_of_notMem ht, norm_zero]
        positivity
    _ = 2 * Real.log 2 * a := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

/-- The total odd-frequency contribution is o(n), uniformly over all masks of [0,1]. -/
theorem odd_savings :
    let w := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ M : Set ℝ,
      ‖∫ t in (0:ℝ)..1, M.indicator (fun u =>
        ∑ p ∈ ((range (n+1)).product (range (n+1))).filter
          (fun p => Odd ((p.1 : ℤ)+(p.2 : ℤ)-(n : ℤ))),
          ((w p.1 * w p.2 : ℝ) : ℂ) * E (((p.1 : ℝ)+(p.2 : ℝ)-(n : ℝ))*u)) t‖ ≤ ε*n := by
  intro w E ε hε
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).bound
    (show 0 < ε/8 by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hsmall)
  refine ⟨max N 2, ?_⟩
  intro n hn he M
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hlog := hN n ((le_max_left _ _).trans hn)
  have hroot := Real.sq_sqrt (Nat.cast_nonneg n)
  have hlog' : Real.log n ≤ ε/8 * Real.sqrt n := by
    simpa only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n),
      abs_of_nonneg (Real.sqrt_nonneg _)] using hlog
  have hroot2 : Real.sqrt ((n:ℝ)+1) ≤ 2 * Real.sqrt n := by
    have := Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
    have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith [Real.sqrt_nonneg (n:ℝ), Real.sqrt_nonneg ((n:ℝ)+1)]
  have hcoef : 2 * Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (norm_bound n hn2 he M).trans ?_
  calc
    _ ≤ 2 * ((2*Real.sqrt n) * (ε/8 * Real.sqrt n)) :=
      mul_le_mul hcoef (mul_le_mul hroot2 hlog' (Real.log_natCast_nonneg n) (by positivity))
        (by positivity) (by norm_num)
    _ ≤ ε*n := by nlinarith [mul_nonneg hε.le (Nat.cast_nonneg n), congrArg (fun t : ℝ => ε*t) hroot]

end SqrtBandOddSavings

theorem Conjectures.Cuts.Task4c9f1783c4cf83b9134db619 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, Even x6 → ∀ (x9 : Set ℝ), ‖∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), x9.indicator (fun (x11 : ℝ) => ∑ x12 ∈ (Finset.range (x6 + (1 : ℕ))).product (Finset.range (x6 + (1 : ℕ))) with Odd ((↑x12.1 : ℤ) + (↑x12.2 : ℤ) - (↑x6 : ℤ)), (↑(x1 x12.1 * x1 x12.2) : ℂ) * x2 (((↑x12.1 : ℝ) + (↑x12.2 : ℝ) - (↑x6 : ℝ)) * x11)) x10‖ ≤ x3 * (↑x6 : ℝ)) := SqrtBandOddSavings.odd_savings
