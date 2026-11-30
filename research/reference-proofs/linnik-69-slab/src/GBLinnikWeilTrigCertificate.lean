import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Positivity

open Finset Filter
namespace GBLinnikWeilTrigCertificate

noncomputable def term (x : ℝ) (p n : ℕ) : ℝ :=
  x^(2*n+p) / ((2*n+p).factorial:ℝ)

noncomputable def rSum (x : ℝ) (p n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1)^i * term x p i

def qSum (x : ℚ) (p n : ℕ) : ℚ :=
  ∑ i ∈ range n, (-1)^i * (x^(2*i+p) / ((2*i+p).factorial:ℚ))

theorem cast_qSum (x : ℚ) (p n : ℕ) :
    (qSum x p n : ℝ) = rSum (x:ℝ) p n := by
  simp [qSum,rSum,term,Rat.cast_sum]

theorem tail_anti {x : ℝ} (hx : 0 ≤ x) (h₄ : x ≤ 4) (p : ℕ) :
    Antitone (fun n => term x p (2+n)) := by
  apply antitone_nat_of_succ_le
  intro n
  let k := 2*(2+n)+p
  have h : 2*(2+(n+1))+p = k+2 := by dsimp [k]; omega
  change x^(2*(2+(n+1))+p) / ((2*(2+(n+1))+p).factorial:ℝ) ≤ x^k/(k.factorial:ℝ)
  rw [h, Nat.factorial_succ, Nat.factorial_succ, pow_add, Nat.cast_mul, Nat.cast_mul]
  have hfac : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hk : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by dsimp [k]; omega)
  have hfactor : x^2 ≤ ((k+2:ℕ):ℝ)*((k+1:ℕ):ℝ) := by
    push_cast
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h₄), mul_nonneg (show (0:ℝ) ≤ k by positivity)
      (sub_nonneg.mpr hk)]
  apply (div_le_div_iff₀ (by positivity) hfac).mpr
  have h := mul_le_mul_of_nonneg_left hfactor
    (show (0:ℝ) ≤ x^k*(k.factorial:ℝ) by positivity)
  nlinarith only [h]

theorem split_terms (x : ℝ) (p n : ℕ) :
    rSum x p (2+n) =
      rSum x p 2 + ∑ i ∈ range n, (-1)^i * term x p (2+i) := by
  unfold rSum
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  norm_num

theorem alternating {x l : ℝ} (hx : 0 ≤ x) (h₄ : x ≤ 4) (p n : ℕ)
    (H : Tendsto (fun n => rSum x p n) atTop (nhds l)) :
    rSum x p (2+2*n) ≤ l ∧ l ≤ rSum x p (2+(2*n+1)) := by
  have hs : Tendsto (fun n : ℕ => rSum x p (2+n)) atTop (nhds l) := by
    apply H.comp
    refine tendsto_atTop_mono (fun n : ℕ => ?_) tendsto_id
    simp
  have hs' := hs.sub (tendsto_const_nhds (x := rSum x p 2))
  have ht : Tendsto (fun n => ∑ i ∈ range n, (-1)^i * term x p (2+i)) atTop
      (nhds (l-rSum x p 2)) := by
    apply hs'.congr
    intro n
    change rSum x p (2+n)-rSum x p 2 = _
    rw [split_terms]
    ring
  have hl := (tail_anti hx h₄ p).alternating_series_le_tendsto ht n
  have hh := (tail_anti hx h₄ p).tendsto_le_alternating_series ht n
  simp only [split_terms]
  constructor <;> linarith only [hl,hh]

theorem cos_bounds {x : ℚ} (hx : 0 ≤ x) (hx₄ : x ≤ 4) (n : ℕ) :
    (qSum x 0 (2+2*n):ℝ) ≤ Real.cos (x:ℝ) ∧
      Real.cos (x:ℝ) ≤ (qSum x 0 (2+(2*n+1)):ℝ) := by
  have h := (Real.hasSum_cos (x:ℝ)).tendsto_sum_nat
  simp only [cast_qSum]
  apply alternating (by exact_mod_cast hx) (by exact_mod_cast hx₄)
  simpa [rSum,term,mul_div_assoc] using h

theorem sin_bounds {x : ℚ} (hx : 0 ≤ x) (hx₄ : x ≤ 4) (n : ℕ) :
    (qSum x 1 (2+2*n):ℝ) ≤ Real.sin (x:ℝ) ∧
      Real.sin (x:ℝ) ≤ (qSum x 1 (2+(2*n+1)):ℝ) := by
  have h := (Real.hasSum_sin (x:ℝ)).tendsto_sum_nat
  simp only [cast_qSum]
  apply alternating (by exact_mod_cast hx) (by exact_mod_cast hx₄)
  simpa [rSum,term,mul_div_assoc] using h

#print axioms cos_bounds
#print axioms sin_bounds
end GBLinnikWeilTrigCertificate
