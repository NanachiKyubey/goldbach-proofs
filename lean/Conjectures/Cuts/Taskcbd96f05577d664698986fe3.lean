import Mathlib

namespace Conjectures.Cuts.Taskcbd96f05577d664698986fe3_aux

lemma exp_nineteen_fifths_le : Real.exp (19 / 5 : ℝ) ≤ 45 := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h4 : (Real.exp 1) ^ (4 : ℕ) < (2.7182818286 : ℝ) ^ (4 : ℕ) := by gcongr
  have hsum : Real.exp (19 / 5 : ℝ) * Real.exp (1 / 5 : ℝ) = (Real.exp 1) ^ (4 : ℕ) := by
    rw [← Real.exp_add, show (19 / 5 : ℝ) + 1 / 5 = 4 by norm_num]
    have h := Real.exp_nat_mul (1 : ℝ) 4
    simp
  have h20 : (21 / 20 : ℝ) ≤ Real.exp (1 / 20) := by
    linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
  have heq : Real.exp (1 / 5 : ℝ) = (Real.exp (1 / 20 : ℝ)) ^ (4 : ℕ) := by
    have h := Real.exp_nat_mul (1 / 20 : ℝ) 4
    have h' : ((4 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 / 5 := by norm_num
    rw [h'] at h
    exact h
  have hlow : ((21 / 20 : ℝ)) ^ (4 : ℕ) ≤ Real.exp (1 / 5 : ℝ) := by
    rw [heq]
    exact pow_le_pow_left₀ (by norm_num) h20 4
  have hL : (0 : ℝ) < ((21 / 20 : ℝ)) ^ (4 : ℕ) := by norm_num
  have hle : Real.exp (19 / 5 : ℝ) ≤
      (2.7182818286 : ℝ) ^ (4 : ℕ) / ((21 / 20 : ℝ)) ^ (4 : ℕ) := by
    rw [le_div_iff₀ hL]
    calc Real.exp (19 / 5 : ℝ) * ((21 / 20 : ℝ)) ^ (4 : ℕ)
        ≤ Real.exp (19 / 5 : ℝ) * Real.exp (1 / 5 : ℝ) := by gcongr
      _ = (Real.exp 1) ^ (4 : ℕ) := hsum
      _ ≤ (2.7182818286 : ℝ) ^ (4 : ℕ) := le_of_lt h4
  have hfin : (2.7182818286 : ℝ) ^ (4 : ℕ) / ((21 / 20 : ℝ)) ^ (4 : ℕ) ≤ 45 := by norm_num
  linarith

lemma log_ten_gt : (9 / 4 : ℝ) < Real.log 10 := by
  have hneg : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    calc (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ)
        ≤ Real.exp (-(1 / 4 : ℝ)) * Real.exp (1 / 4 : ℝ) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hq : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by nlinarith
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ (2 : ℕ) := by
    have h := Real.exp_nat_mul (1 : ℝ) 2
    simp
  have hexp : Real.exp (9 / 4 : ℝ) = (Real.exp 1) ^ (2 : ℕ) * Real.exp (1 / 4 : ℝ) := by
    rw [show (9 / 4 : ℝ) = 2 + 1 / 4 by norm_num, Real.exp_add, h2]
  have hp : (Real.exp 1) ^ (2 : ℕ) ≤ (2.7182818286 : ℝ) ^ (2 : ℕ) := by gcongr
  have hlt : Real.exp (9 / 4 : ℝ) < 10 := by
    rw [hexp]
    have hmul : (Real.exp 1) ^ (2 : ℕ) * Real.exp (1 / 4 : ℝ) ≤
        (2.7182818286 : ℝ) ^ (2 : ℕ) * (4 / 3) :=
      mul_le_mul hp hq (by positivity) (by positivity)
    linarith [show (2.7182818286 : ℝ) ^ (2 : ℕ) * (4 / 3) < 10 by norm_num]
  have hl := Real.log_lt_log (Real.exp_pos _) hlt
  rwa [Real.log_exp] at hl

lemma exp_exp_lt : Real.exp (Real.exp (19 / 5 : ℝ)) < (10 : ℝ) ^ (20 : ℕ) := by
  have h45 : (45 : ℝ) < 20 * Real.log 10 := by linarith [log_ten_gt]
  have hlp : Real.log ((10 : ℝ) ^ (20 : ℕ)) = 20 * Real.log 10 := by
    rw [Real.log_pow]
    norm_num
  calc Real.exp (Real.exp (19 / 5 : ℝ)) ≤ Real.exp 45 := by
        exact Real.exp_le_exp.mpr exp_nineteen_fifths_le
    _ < Real.exp (Real.log ((10 : ℝ) ^ (20 : ℕ))) := by
        apply Real.exp_lt_exp.mpr
        linarith
    _ = (10 : ℝ) ^ (20 : ℕ) := Real.exp_log (by norm_num)

end Conjectures.Cuts.Taskcbd96f05577d664698986fe3_aux

theorem Conjectures.Cuts.Taskcbd96f05577d664698986fe3 :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) < x4 → (10 : ℕ) ^ (20 : ℕ) < x4 → -(9 / 5 : ℝ) * ↑x4 ≤ (∫ (x10 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x10 ^ (2 : ℕ) * x1 (-↑x4 * x10)).re := by
  intro _ _ _ x4 _ _ hup _ hbig
  have hcast : ((10 : ℝ) ^ (20 : ℕ)) < (x4 : ℝ) := by exact_mod_cast hbig
  exfalso
  linarith [Conjectures.Cuts.Taskcbd96f05577d664698986fe3_aux.exp_exp_lt]
