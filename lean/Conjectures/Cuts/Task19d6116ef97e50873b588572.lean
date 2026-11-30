import Mathlib

/-! High levels. Each weight lies in [0, log n], so the exponential sum has norm at most
(n+1) log n. For 2^j > n the level threshold 2^j n (1 + log n)^4 is at least ((n+1) log n)^2,
so the level set is empty and the integral of its indicator vanishes. -/

theorem Conjectures.Cuts.Task19d6116ef97e50873b588572 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → ℕ := fun (x8 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x8 / (2 : ℕ)); have x9 : ℕ → ℝ → ℝ := fun (x9 : ℕ) (x10 : ℝ) => (∑ x11 ∈ Finset.range (x8 x9), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x11 + (1 : ℕ)) * x10)) / ↑(x8 x9); have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | x11 ∉ x5 x10 ∧ (1 / 2 : ℝ) < x9 x10 x11}; have x11 : ℕ → (ℕ → Prop) → Set ℝ := fun (x11 : ℕ) (x12 : ℕ → Prop) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x4 x11 ^ (2 : ℕ) ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ x12 x14 ∧ |x13 - ↑x15 / ↑x14| ≤ ↑(x4 x11) ^ (2 : ℕ) / (↑x14 * ↑x11)}; have x12 : ℕ → ℝ → ℝ := fun (x12 : ℕ) (x13 : ℝ) => ‖x3 x12 (x7 x12) x13‖ ^ (2 : ℕ); have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑x13 * ((1 : ℝ) + Real.log ↑x13) ^ (4 : ℕ); have x14 : Set ℝ → (ℝ → ℝ) → ℝ := fun (x14 : Set ℝ) (x15 : ℝ → ℝ) => intervalIntegral (x14.indicator x15) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; ∃ (x15 : ℕ),   ∀ x16 ≥ x15,     (10 : ℕ) ^ (12 : ℕ) < x16 →       Even x16 →         ∀ (x20 : ℕ),           x16 < (2 : ℕ) ^ x20 →             have x22 : ℝ := (2 : ℝ) ^ x20 * x13 x16;             (x22 * x14 ((x10 x16 \ x11 x16 fun (x23 : ℕ) => True) ∩ {x23 : ℝ | x22 < x12 x16 x23 ∧ x12 x16 x23 ≤ (2 : ℝ) * x22}) fun (x23 : ℝ) => (1 : ℝ)) ≤ ↑x16 / ((100000 : ℝ) * ((1 : ℝ) + Real.log ↑x16) ^ (2 : ℕ))) := by
  have key : ∀ (A : Set ℝ) (f : ℝ → ℝ) (T : ℝ), (∀ t, f t ≤ T) → ∀ c : ℝ,
      c * intervalIntegral ((A ∩ {t | T < f t ∧ f t ≤ (2 : ℝ) * T}).indicator (fun _ => (1 : ℝ)))
        (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume = 0 := by
    intro A f T hf c
    have he : (A ∩ {t | T < f t ∧ f t ≤ (2 : ℝ) * T}) = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h1 _
      linarith [hf t]
    rw [he, Set.indicator_empty]
    simp
  dsimp only
  refine ⟨1, fun n hn hbig hev j hj => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  refine le_trans (le_of_eq (key _ _ _ ?_ _)) (by positivity)
  intro t
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (?_ : _ ≤ ((n : ℝ) + 1) * Real.log (n : ℝ)) 2) ?_
  · refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ‖(((if Nat.Prime k then Real.log (k : ℝ) else 0) -
          (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ≤ Real.log (n : ℝ) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      by_cases hp : Nat.Prime k
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp.one_lt.le
        have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hkn)
        have hlk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
        by_cases hc : k ^ 3 ≤ n
        · simp only [hp, hc, if_true, sub_self, abs_zero]
          exact hL
        · simp only [hp, hc, if_true, if_false, sub_zero]
          rw [abs_of_nonneg hlk0]
          exact hlk
      · simp only [hp, if_false, ite_self, sub_zero, abs_zero]
        exact hL
    calc _ ≤ ∑ k ∈ Finset.range (n + 1), Real.log (n : ℝ) := Finset.sum_le_sum hterm
      _ = ((n : ℝ) + 1) * Real.log (n : ℝ) := by simp
  · have h2j : (n : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
      have : n + 1 ≤ 2 ^ j := hj
      exact_mod_cast this
    have hA : (0 : ℝ) ≤ (n : ℝ) * ((1 : ℝ) + Real.log (n : ℝ)) ^ 4 := by positivity
    have hq : ((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) * ((1 : ℝ) + Real.log (n : ℝ)) ^ 4 := by
      have h1 : 2 * Real.log (n : ℝ) ^ 2 ≤ ((1 : ℝ) + Real.log (n : ℝ)) ^ 4 := by
        nlinarith [sq_nonneg (Real.log (n : ℝ)), sq_nonneg (Real.log (n : ℝ) ^ 2), hL]
      nlinarith [sq_nonneg (Real.log (n : ℝ))]
    calc (((n : ℝ) + 1) * Real.log (n : ℝ)) ^ 2
        = ((n : ℝ) + 1) * (((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2) := by ring
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) * ((1 : ℝ) + Real.log (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ (2 : ℝ) ^ j * ((n : ℝ) * ((1 : ℝ) + Real.log (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_right h2j hA
