import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Finset
namespace GBLinnikWeilExpCertificate

def qSum (x : ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, x^i/(i.factorial:ℚ)
def remainder (x : ℚ) (n : ℕ) : ℚ :=
  x^n * (n+1) / ((n.factorial:ℚ)*n)

theorem sum_cast (x : ℚ) (n : ℕ) :
    (qSum x n : ℝ) = ∑ i ∈ range n, (x:ℝ)^i/(i.factorial:ℝ) := by
  simp [qSum,Rat.cast_sum]

theorem sum_positive {x : ℚ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    0 < qSum x n := by
  cases n with
  | zero => omega
  | succ n =>
    unfold qSum
    rw [sum_range_succ']
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
    exact add_pos_of_nonneg_of_pos (sum_nonneg (fun i _ => by positivity)) zero_lt_one

def positive (x : ℚ) (n m : ℕ) : ℚ × ℚ :=
  let z := x/m
  ((qSum z n)^m, (qSum z n + remainder z n)^m)

theorem positive_spec {x : ℚ} {n m : ℕ} (hx : 0 ≤ x) (hm : 0 < m)
    (hxm : x ≤ m) (hn : 0 < n) :
    0 < (positive x n m).1 ∧
    (↑(positive x n m).1 : ℝ) ≤ Real.exp (x:ℝ) ∧
      Real.exp (x:ℝ) ≤ (↑(positive x n m).2 : ℝ) := by
  let z : ℚ := x/m
  have hmQ : 0 < (m:ℚ) := by exact_mod_cast hm
  have hz : 0 ≤ z := div_nonneg hx hmQ.le
  have hz₁ : z ≤ 1 := (div_le_iff₀ hmQ).2 (by simpa using hxm)
  have hzR : 0 ≤ (z:ℝ) := by exact_mod_cast hz
  have hz₁R : (z:ℝ) ≤ 1 := by exact_mod_cast hz₁
  have hQpos := sum_positive hz hn
  have hlo := Real.sum_le_exp_of_nonneg hzR n
  have hhi := Real.exp_bound' hzR hz₁R hn
  have eq : Real.exp (x:ℝ) = (Real.exp (z:ℝ))^m := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [z,Rat.cast_div,Rat.cast_natCast]
    field_simp
  have hs : 0 ≤ (qSum z n : ℝ) := by exact_mod_cast hQpos.le
  have hlop : (qSum z n : ℝ)^m ≤ (Real.exp (z:ℝ))^m :=
    pow_le_pow_left₀ hs (by rwa [sum_cast]) _
  have hhip : (Real.exp (z:ℝ))^m ≤ ((qSum z n + remainder z n:ℚ) : ℝ)^m := by
    apply pow_le_pow_left₀ (Real.exp_pos _).le _ _
    simpa [sum_cast,remainder] using hhi
  change 0 < (qSum z n)^m ∧ _ ≤ _ ∧ _ ≤ _
  refine ⟨pow_pos hQpos _, ?_, ?_⟩
  · simpa [positive,z,eq] using hlop
  · simpa [positive,z,eq] using hhip

def bounds (x : ℚ) (n m : ℕ) : ℚ × ℚ :=
  if 0 ≤ x then positive x n m
  else let b := positive (-x) n m
       (b.2⁻¹, b.1⁻¹)

theorem bounds_spec {x : ℚ} {n m : ℕ} (hm : 0 < m)
    (hxm : |x| ≤ m) (hn : 0 < n) :
    (↑(bounds x n m).1 : ℝ) ≤ Real.exp (x:ℝ) ∧
      Real.exp (x:ℝ) ≤ (↑(bounds x n m).2 : ℝ) := by
  unfold bounds
  split
  · rename_i hx
    exact (positive_spec hx hm (by simpa [abs_of_nonneg hx] using hxm) hn).2
  · rename_i hx
    have hx' : 0 ≤ -x := by linarith
    obtain ⟨hp,hl,hh⟩ := positive_spec hx' hm (by simpa [abs_of_neg (lt_of_not_ge hx)] using hxm) hn
    have hpR : 0 < ((positive (-x) n m).1:ℝ) := by exact_mod_cast hp
    have hpr := Real.exp_pos ((-x:ℚ):ℝ)
    have he : Real.exp (x:ℝ) = (Real.exp ((-x:ℚ):ℝ))⁻¹ := by simp [Real.exp_neg]
    simpa only [Rat.cast_inv, he] using
      And.intro ((inv_le_inv₀ (hpr.trans_le hh) hpr).mpr hh)
        ((inv_le_inv₀ hpr hpR).mpr hl)

theorem expFromChecked {x l h : ℚ} {n m : ℕ}
    (hm : 0 < m) (hxm : |x| ≤ m) (hn : 0 < n)
    (hl : l ≤ (bounds x n m).1) (hh : (bounds x n m).2 ≤ h) :
    (l:ℝ) ≤ Real.exp (x:ℝ) ∧ Real.exp (x:ℝ) ≤ (h:ℝ) :=
  let h' := bounds_spec hm hxm hn
  ⟨((Rat.cast_le (K := ℝ)).mpr hl).trans h'.1,
    h'.2.trans ((Rat.cast_le (K := ℝ)).mpr hh)⟩

/-- Log bounds need no independent logarithm evaluator. Check the upper
exponential bound at the left endpoint and the lower at the right endpoint. -/
theorem logFromChecked {x l h : ℚ} {nl ml nh mh : ℕ} (hx : 0 < x)
    (hml : 0 < ml) (hxl : |l| ≤ ml) (hnl : 0 < nl)
    (hmh : 0 < mh) (hxh : |h| ≤ mh) (hnh : 0 < nh)
    (hl : (bounds l nl ml).2 ≤ x) (hh : x ≤ (bounds h nh mh).1) :
    (l:ℝ) ≤ Real.log (x:ℝ) ∧ Real.log (x:ℝ) ≤ (h:ℝ) := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have h1 := (bounds_spec hml hxl hnl).2.trans ((Rat.cast_le (K := ℝ)).mpr hl)
  have h2 := ((Rat.cast_le (K := ℝ)).mpr hh).trans (bounds_spec hmh hxh hnh).1
  rw [← Real.exp_log hx'] at h1 h2
  exact ⟨Real.exp_le_exp.mp h1, Real.exp_le_exp.mp h2⟩

/-- This is the actual tiny-tail cap used to replace a zero upper bound in
the Decimal h_T evaluator. -/
theorem small_exp_tail {t : ℝ} (ht : 40 ≤ t) :
    Real.exp (-t) ≤ ((5/1000000000000000000:ℚ):ℝ) := by
  have hh := (expFromChecked (x := -40) (l := 0) (h := 5/1000000000000000000)
    (m := 40) (n := 12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2
  exact (Real.exp_le_exp.mpr (show -t ≤ ((-40:ℚ):ℝ) by norm_num; linarith)).trans hh

#print axioms logFromChecked
#print axioms small_exp_tail
#print axioms positive_spec
#print axioms bounds_spec
end GBLinnikWeilExpCertificate
