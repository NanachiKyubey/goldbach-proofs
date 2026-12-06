import Goldbach.MajorArcSqrtAuxCharacter
import Goldbach.MajorArcGRHAux

/-!
# Square-root major-arc estimate under Dirichlet GRH

The character estimate uses the closed explicit formula on dyadic blocks.
The reduction over the units reuses the character expansion, Parseval,
and the Ramanujan sum from `Goldbach.MajorArcGRHAux`.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- Λ on a major arc with square-root dependence on the twist. -/
def MajorArcSqrtBound : Prop :=
  ∃ (K : ℝ) (A : ℕ), 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N → |β| ≤ 1 / 2 →
    ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
      K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * (Real.log (2 * q * N)) ^ A

private theorem twisted_coprime_part_bound {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (N : ℕ) (β E : ℝ)
    (hE : ∀ χ : DirichletCharacter ℂ q,
      ‖expSum (fun n => vM n * χ (n : ZMod q)) N β -
        (if χ = 1 then expSum (fun _ => 1) N β else 0)‖ ≤ E) :
    ‖(∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), vM n * e (n * ((a : ℝ) / q + β))) -
      muOverPhi q * expSum (fun _ => 1) N β‖ ≤ Real.sqrt q.totient * E := by
  let w (x : ZMod q) := ZMod.stdAddChar ((a : ZMod q) * x)
  let U := ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), vM n * e (n * ((a : ℝ) / q + β))
  let V := expSum (fun _ => 1) N β
  let D (χ : DirichletCharacter ℂ q) :=
    expSum (fun n => vM n * χ (n : ZMod q)) N β - (if χ = 1 then V else 0)
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hCoeff : gcoef w 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
    simp only [gcoef, MulChar.one_apply_coe, one_mul, w]
    rw [← hu]
    exact sum_units_stdAddChar_mul q u
  have hMain : (∑ χ : DirichletCharacter ℂ q, gcoef w χ * (if χ = 1 then V else 0)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) * V := by
    simp [mul_ite, hCoeff]
  have hExpand : (∑ χ : DirichletCharacter ℂ q,
      gcoef w χ * expSum (fun n => vM n * χ (n : ZMod q)) N β) = (q.totient : ℂ) * U := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Icc 1 N,
          (vM n * e (n * β)) * (χ (n : ZMod q) * gcoef w χ) := by
        simp only [expSum, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = ∑ n ∈ Icc 1 N, (vM n * e (n * β)) *
          ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * gcoef w χ := by
        rw [sum_comm]
        simp only [mul_sum]
      _ = _ := by
        simp_rw [sum_char_natCast_mul_gcoef]
        dsimp only [U]
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun n _ => ?_
        by_cases hn : n.Coprime q
        · simp only [if_pos hn, w, stdAddChar_mul_natCast, mul_add, e_add]
          ring
        · simp [hn]
  have hCentered : (∑ χ : DirichletCharacter ℂ q, gcoef w χ * D χ) =
      (q.totient : ℂ) * (U - muOverPhi q * V) := by
    simp only [D, mul_sub, sum_sub_distrib, hExpand, hMain]
    unfold muOverPhi
    field_simp
  have h := norm_sum_gcoef_mul_le w (fun z => (norm_stdAddChar q _).le) D E hE
  rw [hCentered, norm_mul, Complex.norm_natCast, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ hφ).mp h

/-- The sharp-cutoff major-arc estimate with logarithmic exponent two. -/
theorem majorArcSqrtBound_log_sq (H : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N → |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
  obtain ⟨K, hK, hChar⟩ := majorArc_character_bound H
  refine ⟨K + 8, by positivity, ?_⟩
  intro q a N β hq ha hN hβ
  have : NeZero q := ⟨hq.ne'⟩
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let θ := (a : ℝ) / q + β
  let T := Real.sqrt (1 + (N : ℝ) * |β|)
  let Q := Real.sqrt ((q : ℝ) * N)
  let L := Real.log (2 * (q : ℝ) * N)
  let E := K * Real.sqrt N * T * L ^ 2
  let U := ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), vM n * e (n * θ)
  let V := muOverPhi q * expSum (fun _ => 1) N β
  let B := ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Coprime q), vM n * e (n * θ)
  have hU : ‖U - V‖ ≤ Real.sqrt q.totient * E :=
    twisted_coprime_part_bound ha N β E (fun χ => hChar q χ N β hN hβ)
  have hφ : Real.sqrt (q.totient : ℝ) * Real.sqrt (N : ℝ) ≤ Q := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q))
      (Nat.cast_nonneg N))
  have hU' : ‖U - V‖ ≤ K * T * Q * L ^ 2 := by
    refine hU.trans ?_
    calc
      _ = (K * T * L ^ 2) * (Real.sqrt q.totient * Real.sqrt N) := by dsimp only [E]; ring
      _ ≤ (K * T * L ^ 2) * Q := mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = _ := by ring
  have hB : ‖B‖ ≤ 8 * T * Q * L ^ 2 := by
    refine ((norm_noncoprime_part_le q hq N θ).trans (majorArc_log_product_bound q N hN)).trans ?_
    have hT : 1 ≤ T := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
    have hQ : 1 ≤ Q := Real.one_le_sqrt.mpr
      (one_le_mul_of_one_le_of_one_le hqR (by linarith only [hNR]))
    have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hT hQ)
      (show 0 ≤ 8 * L ^ 2 by positivity)
    nlinarith only [h]
  have hSplit : expSum vM N θ = U + B :=
    (sum_filter_add_sum_filter_not (Icc 1 N) (fun n => n.Coprime q) (fun n => vM n * e (n * θ))).symm
  change ‖expSum vM N θ - V‖ ≤ (K + 8) * T * Q * L ^ 2
  rw [hSplit, add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add hU' hB).trans_eq (by ring))

/-- The square-root major-arc estimate under Dirichlet GRH. -/
theorem majorArcSqrtBound (H : DirichletLZerosOnLine) : MajorArcSqrtBound := by
  obtain ⟨K, hK, h⟩ := majorArcSqrtBound_log_sq H
  exact ⟨K, 2, hK, h⟩

end Goldbach
