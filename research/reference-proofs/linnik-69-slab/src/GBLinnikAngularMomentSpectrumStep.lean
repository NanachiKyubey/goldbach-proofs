import GBLinnikAngularMomentRecurrence
import GBLinnikMinor
open Finset
set_option maxHeartbeats 100000
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii GBLinnikFourier GBLinnikCircle

theorem lin_range (K : ℕ) (t : ℝ) :
    lin (univ : Finset (Fin K)) (rawW K) (rawF K) t =
      ∑ i ∈ range K, (w3 K (i+1):ℂ)*wave ((2^(i+1):ℕ):ℤ) t := by
  unfold lin rawW rawF
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    (w3 K (i+1):ℂ)*wave ((2^(i+1):ℕ):ℤ) t) K

theorem lin_step {K : ℕ} (hK : 4≤K) (t : ℝ) :
    lin (univ : Finset (Fin (K+1))) (rawW (K+1)) (rawF (K+1)) t =
      lin (univ : Finset (Fin K)) (rawW K) (rawF K) t +
      wave ((2^(K-1):ℕ):ℤ) t + wave ((2^K:ℕ):ℤ) t + wave ((2^(K+1):ℕ):ℤ) t := by
  rw [lin_range,lin_range,sum_range_succ]
  have hpoint (i : ℕ) (hi : i∈range K) :
      (w3 (K+1) (i+1):ℂ)*wave ((2^(i+1):ℕ):ℤ) t =
      (w3 K (i+1):ℂ)*wave ((2^(i+1):ℕ):ℤ) t +
      (if i=K-2 then wave ((2^(K-1):ℕ):ℤ) t else 0) +
      (if i=K-1 then wave ((2^K:ℕ):ℤ) t else 0) := by
    rw [increment_w3 hK (mem_range.mp hi)]
    push_cast
    split_ifs with h₁ h₂
    · obtain rfl := h₁
      omega
    · rw [show i+1=K-1 by omega]; ring
    · rw [show i+1=K by omega]; ring
    · ring
  rw [sum_congr rfl hpoint]
  simp only [sum_add_distrib]
  rw [sum_ite_eq', sum_ite_eq', if_pos (mem_range.mpr (by omega : K-2<K)),
    if_pos (mem_range.mpr (by omega : K-1<K))]
  have hw : w3 (K+1) (K+1)=1 := by unfold w3; split_ifs <;> omega
  simp [hw]

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.lin_step
