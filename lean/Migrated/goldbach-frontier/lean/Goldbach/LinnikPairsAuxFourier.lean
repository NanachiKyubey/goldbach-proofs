import Goldbach.LinnikDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact circle orthogonality for the normalized two-power energy. -/

namespace Goldbach

open Filter Finset Linnik MeasureTheory
open scoped Classical

noncomputable section

namespace LinnikPairs

local notation "conjC" => starRingEnd ℂ

@[fun_prop]
private lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

@[fun_prop]
private lemma continuous_expSum (a : ℕ → ℂ) (N : ℕ) : Continuous (expSum a N) :=
  continuous_finsetSum _ fun _ _ => by fun_prop

@[fun_prop]
private lemma continuous_G (l : ℕ) : Continuous (G l) :=
  continuous_finsetSum _ fun _ _ => by fun_prop

private lemma integrable_haar {u : ℝ → ℂ} (hu : Continuous u) : Integrable u haar :=
  hu.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private lemma integral_double_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (u : ι → κ → ℝ → ℂ) (hu : ∀ i j, Continuous (u i j)) :
    (∫ α, ∑ i ∈ s, ∑ j ∈ t, u i j α ∂haar) =
      ∑ i ∈ s, ∑ j ∈ t, ∫ α, u i j α ∂haar := by
  rw [integral_finsetSum s (fun i _ =>
    integrable_haar (continuous_finsetSum t fun j _ => hu i j))]
  exact sum_congr rfl fun i _ => integral_finsetSum t fun j _ => integrable_haar (hu i j)

private lemma integral_integer_phase (k : ℤ) :
    (∫ α, e ((k : ℝ)*α) ∂haar) = if k = 0 then 1 else 0 := by
  rw [haar, circle, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · simp [hk, e]
  have hcast : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hp : ∀ α : ℝ, e ((k : ℝ)*α) = Complex.exp (((k : ℂ)*(2*Real.pi*Complex.I))*α) := by
    intro α
    unfold e
    congr 1
    push_cast
    ring
  simp_rw [hp]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [integral_exp_mul_complex
    (mul_ne_zero hcast (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero))]
  simp [hk, Complex.exp_int_mul_two_pi_mul_I]

private lemma integral_subCount (a : ℕ → ℂ) (N h : ℕ) :
    (∫ α, expSum a N α * conjC (expSum a N α) * e ((h : ℝ)*α) ∂haar) =
      subCount a a N h := by
  let S := Icc 1 N
  have hS : S.filter (fun i => i + h ≤ N) = Icc 1 (N - h) := by
    ext i
    simp only [S, mem_filter, mem_Icc]
    omega
  calc
    _ = ∫ α, ∑ i ∈ S, ∑ j ∈ S, (a i * conjC (a j)) *
        e ((((i : ℤ) - j + h : ℤ) : ℝ)*α) ∂haar := by
      apply integral_congr_ae
      exact Eventually.of_forall fun α => by
        simp only [S, expSum, map_sum, map_mul]
        rw [sum_mul]
        simp only [sum_mul, mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have he : e ((i : ℝ)*α) * e (-((j : ℝ)*α)) * e ((h : ℝ)*α) =
            e ((((i : ℤ) - j + h : ℤ) : ℝ)*α) := by
          rw [← Fourier.e_add, ← Fourier.e_add]
          congr 1
          push_cast
          ring
        rw [Fourier.conj_e, ← he]
        ring
    _ = ∑ i ∈ S, ∑ j ∈ S,
        if (i : ℤ) - j + h = 0 then a i * conjC (a j) else 0 := by
      rw [integral_double_sum _ _ _ (fun _ _ => by fun_prop)]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_integer_phase]
      split_ifs <;> simp
    _ = ∑ i ∈ S, if i + h ≤ N then a i * conjC (a (i+h)) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Icc.mp hi
      by_cases hih : i + h ≤ N
      · rw [if_pos hih, sum_eq_single (i+h)]
        · rw [if_pos (by omega)]
        · intro j _ hj
          rw [if_neg (by omega)]
        · intro hn
          exact (hn (mem_Icc.mpr ⟨by omega, hih⟩)).elim
      · rw [if_neg hih]
        refine sum_eq_zero fun j hj => if_neg ?_
        have hj' := mem_Icc.mp hj
        omega
    _ = _ := by rw [← sum_filter, hS, subCount]

private lemma integral_correlation (X b c : ℕ) :
    (∫ α, F X α * conjC (F X α) * e (((b : ℝ) - c)*α) ∂haar).re =
      (subCount (f X) (f X) (Y X) (Nat.dist b c)).re := by
  rcases le_total c b with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.cast_sub h, F, integral_subCount]
  · have heq (α : ℝ) :
        F X α * conjC (F X α) * e (((b : ℝ) - c)*α) =
          conjC (F X α * conjC (F X α) * e (((c : ℝ) - b)*α)) := by
      rw [map_mul, map_mul, Complex.conj_conj, Fourier.conj_e]
      rw [show -(((c : ℝ) - b)*α) = ((b : ℝ) - c)*α by ring]
      ring
    simp_rw [heq]
    rw [integral_conj, Complex.conj_re, Nat.dist_eq_sub_of_le h, ← Nat.cast_sub h, F,
      integral_subCount]

end LinnikPairs

open LinnikPairs

local notation "conjC" => starRingEnd ℂ

theorem lk_pair_identity_of : lk_pair_identity := by
  intro X
  let l := ell (Y X)
  change (l : ℝ)^2 * pairEnergy X = ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l, _
  by_cases hl : l = 0
  · simp [hl]
  have hl₀ : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  let A : ℝ → ℂ := fun α => F X α * conjC (F X α)
  have hA : Continuous A := by dsimp [A, F]; fun_prop
  calc
    _ = ∫ α, ‖F X α‖^2 * ‖G l α‖^2 ∂haar := by
      change (l : ℝ)^2 * (∫ α, ‖F X α‖^2 * ‖zMean l α‖^2 ∂haar) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun α => by
        change (l : ℝ)^2 * (‖F X α‖^2 * ‖G l α / (l : ℂ)‖^2) = _
        rw [norm_div, Complex.norm_natCast, div_pow]
        field_simp
    _ = (∫ α, A α * (G l α * conjC (G l α)) ∂haar).re := by
      have h (α : ℝ) :
          A α * (G l α * conjC (G l α)) = ((‖F X α‖^2 * ‖G l α‖^2 : ℝ) : ℂ) := by
        simp [A, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      simp_rw [h]
      rw [integral_complex_ofReal, Complex.ofReal_re]
    _ = (∫ α, ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        A α * e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ))*α) ∂haar).re := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun α => by
        simp only [G, map_sum, Fourier.conj_e]
        rw [sum_mul]
        simp only [mul_sum]
        refine sum_congr rfl fun ν _ => sum_congr rfl fun μ _ => ?_
        rw [mul_assoc, ← Fourier.e_add]
        have he : (2 : ℝ)^ν * α + -((2 : ℝ)^μ * α) =
            (((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α := by
          push_cast
          ring
        simp only [he, A, mul_assoc]
    _ = _ := by
      rw [integral_double_sum _ _ _ (fun _ _ => by fun_prop)]
      simp only [Complex.re_sum, A, integral_correlation]

end
end Goldbach
