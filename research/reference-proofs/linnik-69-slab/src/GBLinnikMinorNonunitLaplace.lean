import GBLinnikMajorAnalyticCompactInduced
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset ArithmeticFunction
open scoped BigOperators
noncomputable section

namespace GBLinnikMinorNonunitLaplace

def term (q : ℕ) (Y : ℝ) (n : ℕ) : ℝ :=
  if n.Coprime q then 0 else vonMangoldt n * Real.exp (-(n:ℝ)/Y)

theorem term_nonneg (q : ℕ) (Y : ℝ) (n : ℕ) : 0 ≤ term q Y n := by
  unfold term
  split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]

theorem vonMangoldt_le_nat (n : ℕ) : vonMangoldt n ≤ (n:ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    exact vonMangoldt_le_log.trans (by
      have h := Real.log_le_sub_one_of_pos (show 0 < (n.succ : ℝ) by positivity)
      linarith)

private theorem exponential_tail_term {Y x : ℝ} (hY : 40320 ≤ Y^2) (hYp : 0<Y)
    (hx : Y^2 ≤ x) : x * Real.exp (-x/Y) ≤ 1/x^2 := by
  have hx' : 0 < x := by linarith
  have hE := Real.pow_div_factorial_le_exp (x/Y) (show 0≤x/Y by positivity) 8
  norm_num at hE
  have H : (x/Y)^8 ≤ 40320 * Real.exp (x/Y) := by
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<40320)).mp hE |>.trans_eq (mul_comm ..)
  have Hw := mul_le_mul_of_nonneg_right H (Real.exp_nonneg (-x/Y))
  rw [mul_assoc, ← Real.exp_add, show x/Y + -x/Y = 0 by ring, Real.exp_zero, mul_one] at Hw
  have hY8 : 0 < Y^8 := by positivity
  have L : x^8 * Real.exp (-x/Y) ≤ 40320 * Y^8 := by
    rw [div_pow, div_mul_eq_mul_div] at Hw
    exact (div_le_iff₀ hY8).mp Hw
  have F : 40320 * Y^8 ≤ x^5 := by
    have hx4 : (Y^2)^4 ≤ x^4 := pow_le_pow_left₀ (by positivity) hx _
    rw [← pow_mul] at hx4
    norm_num at hx4
    calc
      _ ≤ x * x^4 := mul_le_mul (hY.trans hx) hx4 (by positivity) hx'.le
      _ = _ := by ring
  have K := L.trans F
  apply (le_div_iff₀ (by positivity : (0:ℝ)<x^2)).2
  have h5 : 0 < x^5 := by positivity
  apply le_of_mul_le_mul_left _ h5
  calc
    _ = x^8 * Real.exp (-x/Y) := by ring
    _ ≤ x^5 * 1 := by simpa only [mul_one] using K

private def telescope (n : ℕ) : ℝ :=
  if 1<n then 1/((n:ℝ)-1) - 1/(n:ℝ) else 0

private theorem telescope_nonneg (n : ℕ) : 0 ≤ telescope n := by
  unfold telescope
  split_ifs with h
  · have H : (1:ℝ) < n := by exact_mod_cast h
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by linarith : 0 < (n:ℝ)-1) (by linarith)
  · exact le_rfl

private theorem inv_sq_le_telescope {n : ℕ} (hn : 1<n) : 1/(n:ℝ)^2 ≤ telescope n := by
  unfold telescope
  rw [ite_eq_left hn]
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have E : 1/((n:ℝ)-1) - 1/(n:ℝ) = 1/(((n:ℝ)-1)*(n:ℝ)) := by
    field_simp [hp.ne',hn0.ne']
    ring
  rw [E]
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hn0.le

private theorem telescope_sum_add_two (N : ℕ) :
    (∑ n ∈ range (N+2), telescope n) = 1 - 1/((N:ℝ)+1) := by
  induction N with
  | zero => norm_num [Finset.sum_range_succ, telescope]
  | succ N IH =>
    rw [show N.succ+2=(N+2)+1 by omega, Finset.sum_range_succ, IH, telescope,
      ite_eq_left (by omega : 1 < N+2)]
    push_cast
    ring_nf

private theorem telescope_sum_le (N : ℕ) : (∑ n ∈ range N, telescope n) ≤ 1 := by
  have bound := telescope_sum_add_two N
  calc
    _ ≤ ∑ n ∈ range (N+2), telescope n := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun n _ _ => telescope_nonneg n)
    _ = _ := bound
    _ ≤ 1 := sub_le_self _ (by positivity)

theorem term_le (q : ℕ) {Y : ℝ} (hY : (10^22:ℝ) ≤ Y) (n : ℕ) :
    term q Y n ≤
      (if n ∈ (range (⌊Y^2⌋₊+1)).filter (fun n => ¬n.Coprime q) then vonMangoldt n else 0) +
      telescope n := by
  classical
  have hYp : 0 < Y := by linarith
  let B := (range (⌊Y^2⌋₊+1)).filter (fun n => ¬n.Coprime q)
  change term q Y n ≤ (if n∈B then vonMangoldt n else 0)+telescope n
  by_cases hcop : n.Coprime q
  · have hN : n ∉ B := fun h => (mem_filter.mp h).2 hcop
    rw [term,ite_eq_left hcop,ite_eq_right hN,zero_add]
    exact telescope_nonneg n
  · by_cases hn : n ∈ range (⌊Y^2⌋₊+1)
    · have hN : n ∈ B := mem_filter.mpr ⟨hn,hcop⟩
      rw [term,ite_eq_right hcop,ite_eq_left hN]
      have hE : Real.exp (-(n:ℝ)/Y) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hYp.le)
      exact (mul_le_of_le_one_right vonMangoldt_nonneg hE).trans
        (le_add_of_nonneg_right (telescope_nonneg n))
    · have hN : n ∉ B := fun h => hn (mem_filter.mp h).1
      rw [term,ite_eq_right hcop,ite_eq_right hN,zero_add]
      have hu : ⌊Y^2⌋₊ < n := by
        simp only [mem_range,not_lt] at hn
        omega
      have hy2 : 40320 ≤ Y^2 := by nlinarith only [hY, sq_nonneg (Y-10^22)]
      have hnY : Y^2 ≤ (n:ℝ) := (Nat.lt_of_floor_lt hu).le
      have hn2 : 1<n := by
        have hh : (1:ℝ) < n := by linarith
        exact_mod_cast hh
      exact (mul_le_mul_of_nonneg_right (vonMangoldt_le_nat n) (Real.exp_nonneg _)).trans
        ((exponential_tail_term hy2 hYp hnY).trans (inv_sq_le_telescope hn2))

theorem partial_bound (q : ℕ) [NeZero q] {Y : ℝ} (hY : (10^22:ℝ) ≤ Y) (N : ℕ) :
    (∑ n ∈ range N, term q Y n) ≤ (q.primeFactors.card : ℝ) * (2*Real.log Y) + 1 := by
  classical
  have hYp : 0 < Y := by linarith
  let X := ⌊Y^2⌋₊
  let B := (range (X+1)).filter (fun n => ¬n.Coprime q)
  have hX : 0 < X := by
    dsimp [X]
    apply Nat.floor_pos.mpr
    nlinarith only [hY, sq_nonneg (Y-10^22)]
  have hsmall :
      (∑ n ∈ range N, if n ∈ B then vonMangoldt n else 0) ≤
        (q.primeFactors.card:ℝ) * (2*Real.log Y) := by
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ n ∈ B, vonMangoldt n := Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => (Finset.mem_filter.mp hn).2) (fun n _ _ => vonMangoldt_nonneg)
      _ ≤ (q.primeFactors.card:ℝ) * Real.log (X:ℝ) :=
        GBLinnikMajorAnalyticCompactInduced.sum_vonMangoldt_not_coprime_le q X (NeZero.pos q) hX
      _ ≤ _ := by
        have HL : Real.log (Y^2)=2*Real.log Y := by
          rw [Real.log_pow]
          norm_num
        rw [← HL]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Real.log_le_log (by exact_mod_cast hX) (Nat.floor_le (by positivity))
  calc
    _ ≤ ∑ n ∈ range N, ((if n ∈ B then vonMangoldt n else 0) + telescope n) :=
      Finset.sum_le_sum (fun n _ => term_le q hY n)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add hsmall (telescope_sum_le N)

theorem summable_term (q : ℕ) [NeZero q] {Y : ℝ} (hY : (10^22:ℝ) ≤ Y) :
    Summable (term q Y) :=
  summable_of_sum_range_le (term_nonneg q Y) (partial_bound q hY)

theorem tsum_bound (q : ℕ) [NeZero q] {Y : ℝ} (hY : (10^22:ℝ) ≤ Y) :
    (∑' n : ℕ, term q Y n) ≤ (q.primeFactors.card : ℝ) * (2*Real.log Y) + 1 :=
  Real.tsum_le_of_sum_range_le (term_nonneg q Y) (partial_bound q hY)

#print axioms tsum_bound

end GBLinnikMinorNonunitLaplace
