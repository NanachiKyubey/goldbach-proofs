import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

theorem Conjectures.Cuts.Taskd6045e2d73edba46c785110e : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => (256 : ℕ) * x5 x6 * x4 x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x6 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∀ x13 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x13 ∉ x7 x11 → ‖∑ x16 ∈ Finset.range (x11 + (1 : ℕ)) with x16 ≤ x11.sqrt, (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13)‖ ≤ (1 / 2 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8)) := by
  dsimp only
  intro ε hε
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1 hlo
  refine ⟨max 1 ⌈X0⌉₊, fun n hn t _ _ => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnX : X0 ≤ (n : ℝ) := le_trans (Nat.le_ceil X0) (by exact_mod_cast le_of_max_le_right hn)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1'
  have hX := hX0 n hnX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogn,
    abs_of_nonneg (Real.rpow_nonneg hnpos.le _)] at hX
  have hterm : ∀ m ∈ (Finset.range (n + 1)).filter (fun m => m ≤ n.sqrt),
      ‖((if Nat.Prime m then Real.log m else 0 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ≤ Real.log n := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hp
    · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (by omega : m ≤ n))
    · simp [hlogn]
  have hcard : (((Finset.range (n + 1)).filter (fun m => m ≤ n.sqrt)).card : ℝ)
      ≤ Real.sqrt n + 1 := by
    have h1 : (Finset.range (n + 1)).filter (fun m => m ≤ n.sqrt) ⊆ Finset.range (n.sqrt + 1) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      rw [Finset.mem_range]
      omega
    have h2 := Finset.card_le_card h1
    rw [Finset.card_range] at h2
    have h3 : (n.sqrt : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    have h4 : (((Finset.range (n + 1)).filter (fun m => m ≤ n.sqrt)).card : ℝ)
        ≤ ((n.sqrt + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h4
    linarith
  have hsq1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1'
  have hsq : Real.sqrt n * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]
    norm_num
  have hmono : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (n : ℝ) ^ ((3 / 4 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (((Finset.range (n + 1)).filter (fun m => m ≤ n.sqrt)).card : ℝ) * Real.log n
      ≤ (Real.sqrt n + 1) * Real.log n := by gcongr
    _ ≤ (2 * Real.sqrt n) * (1 / 4 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
        apply mul_le_mul (by linarith) hX hlogn (by positivity)
    _ = 1 / 2 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [show 2 * Real.sqrt n * (1 / 4 * (n : ℝ) ^ ((1 : ℝ) / 4))
          = 1 / 2 * (Real.sqrt n * (n : ℝ) ^ ((1 : ℝ) / 4)) by ring, hsq]
    _ ≤ 1 / 2 * (n : ℝ) ^ ((3 / 4 : ℝ) + ε) := by gcongr
