import GBLinnikSelbergMellinActualShift
import GBLinnikSelbergWeightedInduction
import GBLinnikSelbergMainMass

open Set MeasureTheory Finset
open scoped ArithmeticFunction
noncomputable section
namespace GBLinnikSelbergFiniteMellin
open GBLinnikSelbergMainMass (taper)
open GBLinnikSelbergWeightedInduction GBLinnikSelbergMellinTransform
open GBLinnikWeilDirichletPrime (c)

def shift (N h : ℕ) : ℝ := (h:ℝ)/N

def support (N h : ℕ) : Finset ℕ := Ico 1 (N-h+1)

def weightNat (N h n : ℕ) : ℝ := taper (shift N h) ((n:ℝ)/N)

theorem tsum_eq_finite {q N h : ℕ} (χ : DirichletCharacter ℂ q)
    (hN : 0<N) (hh : h≤N) :
    (∑' n : ℕ, c χ n * weight (shift N h) (((n+1:ℕ):ℝ)/N)) =
      twisted χ (support N h) (weightNat N h) := by
  have hNp : (0:ℝ)<N := by exact_mod_cast hN
  have hh' : (h:ℝ)≤N := by exact_mod_cast hh
  rw [tsum_eq_sum (s:=range (N-h))]
  · unfold twisted support
    rw [sum_Ico_eq_sum_range, show N-h+1-1=N-h by omega]
    apply sum_congr rfl
    intro n hn
    have hn' : n+1≤N-h := Nat.succ_le_of_lt (mem_range.mp hn)
    have hn'' : ((n+1:ℕ):ℝ)≤(N:ℝ)-h := by
      rw [← Nat.cast_sub hh]
      exact_mod_cast hn'
    have hm : ((↑(n+1:ℕ):ℝ)/N) ∈ Icc (0:ℝ) (1-shift N h) := by
      refine ⟨by positivity,?_⟩
      unfold shift
      rw [show 1-(h:ℝ)/N=((N:ℝ)-h)/N by field_simp]
      exact div_le_div_of_nonneg_right hn'' hNp.le
    rw [weight, indicator_of_mem hm]
    simp only [Nat.add_comm 1 n]
    rfl
  · intro n hn
    have hgt : N-h < n+1 := by have := not_lt.mp (fun hlt => hn (mem_range.mpr hlt)); omega
    have hgt' : (N:ℝ)-h < ((n+1:ℕ):ℝ) := by
      rw [← Nat.cast_sub hh]
      exact_mod_cast hgt
    have hm : ((↑(n+1:ℕ):ℝ)/N) ∉ Icc (0:ℝ) (1-shift N h) := by
      intro hm
      unfold shift at hm
      have eq : (1-(h:ℝ)/N)=((N:ℝ)-h)/N := by field_simp
      exact (not_le_of_gt (by rw [eq]; exact div_lt_div_of_pos_right hgt' hNp)) hm.2
    rw [weight, indicator_of_notMem hm, mul_zero]

end GBLinnikSelbergFiniteMellin
#print axioms GBLinnikSelbergFiniteMellin.tsum_eq_finite
