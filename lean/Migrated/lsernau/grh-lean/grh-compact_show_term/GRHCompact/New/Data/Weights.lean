import GRHCompact.New.Data.Magnitudes

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Size comparisons among nominal weights and weights of the lifts. -/

open Real Set

namespace Data

variable {P} (D : Data P) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)
attribute [local simp] w nominalWeight b₁ b₂

/-! The scale conditions of the data, with the `OfScientific` numerals of `Data.scale` written
out, and the linear consequences of them used below. -/

private lemma c_le_log_logB : (1000000000000 : ℝ) * P.c ≤ Real.log D.logB := by
  have := D.scale.1; rwa [show (1e12 : ℝ) = 1000000000000 by norm_num] at this

private lemma logX_mul_le_logX₁ : (1000000 : ℝ) * D.logX ≤ D.logX₁ := by
  have := D.scale.2.2.1; rwa [show (1e6 : ℝ) = 1000000 by norm_num] at this

private lemma logX₁_mul_le_logB : (1000000 : ℝ) * D.logX₁ ≤ D.logB := by
  have := D.scale.2.2.2.1; rwa [show (1e6 : ℝ) = 1000000 by norm_num] at this

private lemma logX_ge : (1000000 : ℝ) ≤ D.logX := by
  have := mul_le_mul_of_nonneg_left ((c_ge (P := P)).1 : (64 : ℝ) ≤ P.c)
    (by norm_num : (0 : ℝ) ≤ 1000000000000)
  linarith [D.c_le_log_logB, D.scale.2.1]

/-- Discharges the exponent inequality `l < l'` that `Data.le_of_hasLogBound` requires, and the
side condition of `Data.HasLogBound.of_mem_Icc`, from the scale conditions of the data. -/
local macro "scale_lin" : tactic => `(tactic|
  (try simp only [max_def]) <;> (try split_ifs) <;>
    linarith [D.scale.2.1, D.c_le_log_logB, D.logX_mul_le_logX₁, D.logX₁_mul_le_logB, D.logX_ge,
      (c_ge (P := P)).2.1])

lemma nominalWeight_mem_Icc :
  D.nominalWeight σ ∈ Icc (D.a / D.x₁) (D.a / D.x) := by
  simp [mem_Icc]; split <;> simp_all <;> refine D.le_of_hasLogBound (e := ?_)
  all_goals scale_lin

instance {u} : D.HasLogBound u (D.nominalWeight σ) (D.logB + ite u 1 (-D.logX₁)) := by
  refine .of_mem_Icc _ _ (nominalWeight_mem_Icc ..) (a := ?_)
  cases u <;> scale_lin

@[simp, bound] lemma nominalWeight_nonneg : 0 ≤ D.nominalWeight σ := (HasLogBound.pos D).le

/-- At every infinite place σ of E, the nominal weight w(σ) = `Data.nominalWeight` σ satisfies w(σ)
+ x⁴² ≤ 2b. -/
lemma nominalWeight_add_le : D.nominalWeight σ + D.x ^ 42 ≤ 2 * D.b := by
  grw [(nominalWeight_mem_Icc ..).2, a, D.roundUp_mem_Icc.2, two_mul, add_div,
    add_assoc]
  simp
  refine D.le_of_hasLogBound
    (l := max ((↑P.N₀ : ℝ) + (11 * D.logX + D.logB.log / 5) + -D.logX) ((↑42 : ℝ) * D.logX) + 1)
    (l' := D.logB) (e := ?_)
  scale_lin

lemma nominalWeight_le_w_sub j σ : D.nominalWeight σ ≤
  D.w j σ - D.h₂ := by simp; split <;> grw [← D.roundUp_mem_Icc.1] <;> bound

include hj

/-- For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) exceeds the nominal weight
w(σ) by at most x^42. -/
lemma w_le_nominalWeight_add : D.w j σ ≤ D.nominalWeight σ + D.x ^ 42 := by
  simp; split <;> grw [hj, D.roundUp_mem_Icc.2] <;> simp [add_assoc] <;>
    refine D.le_of_hasLogBound (e := ?_)
  all_goals scale_lin

/-- For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) is at most 2b. -/
lemma w_le_two_mul_b :
  D.w j σ ≤ 2 * D.b := by grw [w_le_nominalWeight_add _ hj, nominalWeight_add_le]

instance : D.HasLogUpper (D.w 0 σ) (2 + D.logB) :=
  hasLogUpper_of_le_of_nonneg (D.w_le_two_mul_b bot_le _)

instance {l} [D.HasLogLower (D.nominalWeight σ) l] :
  D.HasLogLower (D.w j σ) l := by grind [HasLogBound, D.nominalWeight_le_w_sub j σ]

/-- For j ≤ 2m and every infinite place σ of E, log w_j(σ) ≤ log w(σ) + 1/x, where w_j is the j-th
weight and w = `Data.nominalWeight` is the nominal weight. -/
lemma log_w_le : log (D.w j σ) ≤ log (D.nominalWeight σ) + D.x⁻¹ := by
  grw [log_le_iff_le_exp, w_le_nominalWeight_add _ hj, exp_add, exp_log, ← add_one_le_exp, mul_add,
    add_comm] <;> simp [HasLogBound.pos D, -nominalWeight, -w]
  refine D.le_of_hasLogBound (l := (↑42 : ℝ) * D.logX)
    (l' := D.logB + -D.logX₁ + -D.logX) (e := ?_)
  scale_lin
