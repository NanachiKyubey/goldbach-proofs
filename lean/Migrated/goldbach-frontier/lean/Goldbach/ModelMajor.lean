import Goldbach.ModelMajorAux1
import Goldbach.ModelMajorAux2
import Goldbach.ModelMajorAux3

/-!
# Goldbach.ModelMajor: the truncated Ramanujan model on a major arc

Mathlib-only.  Deliverables:

* `Goldbach.totientLowerBound : TotientLowerBound`      (in `Goldbach.ModelMajorAux1`)
* `Goldbach.modelWeightBound : ModelWeightBound`        (in `Goldbach.ModelMajorAux1`)
* `Goldbach.modelWeight_key` (identity (K1))            (in `Goldbach.ModelMajorAux1`)
* `Goldbach.modelMajorArcBoundSharp : ModelMajorArcBoundSharp`   (this file; no factor `1 + N|β|`)
* `Goldbach.modelMajorArcBound : ModelMajorArcBound`    (this file; corollary of the sharp form)

Proof of the major-arc bound.  With `α = a/q + β`, `gcd(a, q) = 1`, `|β| ≤ 1/(2 q Q0)`:

* `S*(α) = ∑_{d ≤ Q0} w_d ∑_{k ≤ N/d} e(d k α)`  (`expSum_model`);
* by (K1) the main term is `∑_{d ≤ Q0, q ∣ d} (w_d / d) ∑_{m ≤ N} e(m β)`  (`mainTerm_eq`);
* for `q ∣ d` the difference of the two `d`-terms is at most `|w_d| (π + 1)`
  (`ModelMajor.norm_major_dvd`, exact block identity);
* for `q ∤ d` the `d`-term is at most `|w_d| (q/r + q/(q - r))`, `r = d a mod q`
  (`ModelMajor.norm_major_not_dvd`), and the residues `d a mod q` run over a permutation of the
  residues on each block of `q` consecutive `d` (`ModelMajor.sum_resBound_mod_le`).
-/

namespace Goldbach

open Finset
open scoped Classical

namespace ModelMajor

/-- `S*(α) = ∑_{d ≤ Q0} w_d ∑_{k ≤ N/d} e(d k α)`. -/
theorem expSum_model (Q0 N : ℕ) (α : ℝ) :
    expSum (model Q0) N α =
      ∑ d ∈ Icc 1 Q0, ((modelWeight Q0 d : ℝ) : ℂ) *
        ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * α) := by
  have h1 : ∀ m ∈ Icc 1 N, model Q0 m * e ((m : ℝ) * α) =
      ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ m),
        ((modelWeight Q0 d : ℝ) : ℂ) * e ((m : ℝ) * α) := by
    intro m _
    unfold model modelR
    rw [Complex.ofReal_sum, sum_mul]
  unfold expSum
  refine (sum_congr rfl h1).trans ?_
  rw [sum_comm' (t' := Icc 1 Q0) (s' := fun d => (Icc 1 N).filter (fun m => d ∣ m))
    (h := by
      intro m d
      simp only [mem_filter]
      tauto)]
  apply sum_congr rfl
  intro d hd
  have hd1 : 0 < d := (mem_Icc.mp hd).1
  rw [sum_filter_dvd_Icc d N hd1, mul_sum]

/-- The main term, distributed over the `d ≤ Q0` with `q ∣ d` by identity (K1). -/
theorem mainTerm_eq (Q0 q N : ℕ) (hq : 0 < q) (β : ℝ) :
    (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β =
      ∑ d ∈ Icc 1 Q0, if q ∣ d then
        ((modelWeight Q0 d / (d : ℝ) : ℝ) : ℂ) * expSum (fun _ => 1) N β else 0 := by
  have hc : (if q ≤ Q0 then muOverPhi q else 0) =
      ((∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d), modelWeight Q0 d / (d : ℝ) : ℝ) : ℂ) := by
    rw [modelWeight_key Q0 q hq]
    split_ifs
    · simp [muOverPhi]
    · simp
  rw [hc, Complex.ofReal_sum, sum_mul, sum_filter]

end ModelMajor

open ModelMajor

/-- I2a, sharp form: the model on a major arc, without the factor `1 + N|β|`. -/
def ModelMajorArcBoundSharp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q → 1 ≤ N →
    (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
    ‖expSum (model Q0) N ((a : ℝ) / q + β) -
        (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
      C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q))

/-- The sharp model major-arc bound, with `C = π + 1`. -/
theorem modelMajorArcBoundSharp : ModelMajorArcBoundSharp := by
  refine ⟨Real.pi + 1, by positivity, ?_⟩
  intro Q0 q a N β Wm hQ0 hq hcop _hN hW hβ
  have hWm : 0 ≤ Wm := (abs_nonneg _).trans (hW 0)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hQ0pos : (0 : ℝ) < (Q0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hL : 0 ≤ 1 + Real.log (q : ℝ) := by linarith
  -- `|d β| ≤ 1/2` for `d ≤ Q0`
  have hdβ : ∀ d : ℕ, d ≤ Q0 → |(d : ℝ) * β| ≤ 1 / 2 := by
    intro d hdQ
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
    have h1 : (d : ℝ) * |β| ≤ (Q0 : ℝ) * (1 / (2 * (q : ℝ) * Q0)) :=
      mul_le_mul (Nat.cast_le.mpr hdQ) hβ (abs_nonneg β) hQ0pos.le
    have h2 : (Q0 : ℝ) * (1 / (2 * (q : ℝ) * Q0)) = 1 / (2 * (q : ℝ)) := by
      rw [mul_one_div, mul_comm (2 * (q : ℝ)) (Q0 : ℝ), ← div_div, div_self hQ0pos.ne']
    have h3 : 1 / (2 * (q : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  -- the bound for each `d`
  have hterm : ∀ d ∈ Icc 1 Q0,
      ‖((modelWeight Q0 d : ℝ) : ℂ) *
            ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β)) -
          (if q ∣ d then ((modelWeight Q0 d / (d : ℝ) : ℝ) : ℂ) * expSum (fun _ => 1) N β
            else 0)‖ ≤
        (if q ∣ d then Wm * (Real.pi + 1) else 0) + Wm * resBound q (d * a % q) := by
    intro d hd
    obtain ⟨hd1, hdQ⟩ := mem_Icc.mp hd
    have hres : 0 ≤ resBound q (d * a % q) := resBound_nonneg q _ (Nat.mod_lt _ hq).le
    by_cases hqd : q ∣ d
    · rw [if_pos hqd, if_pos hqd]
      have h1 := norm_major_dvd (modelWeight Q0 d) d q a N β hd1 hq hqd (hdβ d hdQ)
      have h2 : |modelWeight Q0 d| * (Real.pi + 1) ≤ Wm * (Real.pi + 1) :=
        mul_le_mul_of_nonneg_right (hW d) (by linarith)
      have h3 : 0 ≤ Wm * resBound q (d * a % q) := mul_nonneg hWm hres
      linarith
    · rw [if_neg hqd, if_neg hqd, sub_zero, zero_add, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 := norm_major_not_dvd Q0 q a d (N / d) β hq hcop hd1 hdQ hqd hβ
      exact mul_le_mul (hW d) h1 (norm_nonneg _) hWm
  -- summing over `d`
  have hcard : ((Icc 1 Q0).filter (fun d => q ∣ d)).card = Q0 / q :=
    card_filter_dvd_Icc q Q0 hq
  have hconst : ∑ d ∈ Icc 1 Q0, (if q ∣ d then Wm * (Real.pi + 1) else 0) =
      ((Q0 / q : ℕ) : ℝ) * (Wm * (Real.pi + 1)) := by
    rw [← sum_filter (fun d => q ∣ d) (fun _ => Wm * (Real.pi + 1)), sum_const, hcard,
      nsmul_eq_mul]
  have hstep : ∑ d ∈ Icc 1 Q0,
      ((if q ∣ d then Wm * (Real.pi + 1) else 0) + Wm * resBound q (d * a % q)) =
      ((Q0 / q : ℕ) : ℝ) * (Wm * (Real.pi + 1)) +
        Wm * ∑ d ∈ Icc 1 Q0, resBound q (d * a % q) := by
    rw [sum_add_distrib, hconst, mul_sum]
  have hres := sum_resBound_mod_le Q0 q a hq hcop
  push_cast at hres
  have hcnt : ((Q0 / q : ℕ) : ℝ) ≤ (Q0 : ℝ) / q := Nat.cast_div_le
  have hcq : ((Q0 / q : ℕ) : ℝ) * (q : ℝ) ≤ (Q0 : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self Q0 q
  have hT1 : ((Q0 / q : ℕ) : ℝ) * (Wm * (Real.pi + 1)) ≤
      (Q0 : ℝ) / q * (Wm * (Real.pi + 1)) :=
    mul_le_mul_of_nonneg_right hcnt (mul_nonneg hWm (by linarith))
  have hT3 : (((Q0 / q : ℕ) : ℝ) + 1) * (2 * (q : ℝ) * (1 + Real.log q)) ≤
      (Real.pi + 1) * (((Q0 : ℝ) + q) * (1 + Real.log q)) := by
    have h1 : (((Q0 / q : ℕ) : ℝ) + 1) * (q : ℝ) ≤ (Q0 : ℝ) + q := by linarith
    have h2 : 0 ≤ ((Q0 : ℝ) + q) * (1 + Real.log q) := mul_nonneg (by linarith) hL
    nlinarith [mul_le_mul_of_nonneg_right h1 hL,
      mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) h2]
  have hT2 : Wm * ∑ d ∈ Icc 1 Q0, resBound q (d * a % q) ≤
      Wm * ((Real.pi + 1) * (((Q0 : ℝ) + q) * (1 + Real.log q))) :=
    mul_le_mul_of_nonneg_left (hres.trans hT3) hWm
  rw [expSum_model, mainTerm_eq Q0 q N hq β, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum hterm).trans ?_
  rw [hstep]
  calc ((Q0 / q : ℕ) : ℝ) * (Wm * (Real.pi + 1)) +
        Wm * ∑ d ∈ Icc 1 Q0, resBound q (d * a % q)
      ≤ (Q0 : ℝ) / q * (Wm * (Real.pi + 1)) +
          Wm * ((Real.pi + 1) * (((Q0 : ℝ) + q) * (1 + Real.log q))) := add_le_add hT1 hT2
    _ = (Real.pi + 1) * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)) := by ring

/-- I2a: the model on a major arc (a corollary of the sharp form, same constant). -/
theorem modelMajorArcBound : ModelMajorArcBound := by
  obtain ⟨C, hC, h⟩ := modelMajorArcBoundSharp
  refine ⟨C, hC, ?_⟩
  intro Q0 q a N β Wm hQ0 hq hcop hN hW hβ
  have hWm : 0 ≤ Wm := (abs_nonneg _).trans (hW 0)
  refine (h Q0 q a N β Wm hQ0 hq hcop hN hW hβ).trans ?_
  have hA : 0 ≤ (Q0 : ℝ) / q := div_nonneg (Nat.cast_nonneg Q0) (Nat.cast_nonneg q)
  have hB : 0 ≤ (N : ℝ) * |β| := mul_nonneg (Nat.cast_nonneg N) (abs_nonneg β)
  have hCW : 0 ≤ C * Wm := mul_nonneg hC.le hWm
  apply mul_le_mul_of_nonneg_left _ hCW
  nlinarith [mul_nonneg hB hA]

end Goldbach
