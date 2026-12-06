import Goldbach.DigitsDefs

/-!
# Goldbach.DigitsErrorAuxConv: inversion on `ℤ/K` (`dg_convolution`, module M3)

For `S ⊆ [0, N)` and `N ≤ K`,
`K ∑_{a ∈ S} F(N - a) = ∑_{ℓ < K} S_F(ℓ/K) S(ℓ/K) e(-Nℓ/K)`, where `S_F = expSum F N`.

Proof: `Goldbach.Fourier.kernel_sum` with `M = K`, sums over `m ∈ [1, N]` (weights `F m`) and
`a ∈ S` (weights `1`), the extra phase `e(-Nℓ/K)` and the frequency `m + a - N`.  Since
`1 - N ≤ m + a - N ≤ N - 1 < K`, `K ∣ m + a - N` iff `m + a = N`; then `m = N - a ∈ [1, N]`.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace DigitsError

/-- Divisibility by `K` of the frequency `m + a - N` is equality, in the range of the inversion. -/
lemma conv_dvd_iff {N K s t : ℕ} (hNK : N ≤ K) (hs : s ∈ Icc 1 N) (ht : t < N) :
    ((K : ℤ) ∣ ((s : ℤ) + t - N)) ↔ s + t = N := by
  have hs' := mem_Icc.mp hs
  constructor
  · intro hd
    have habs : |(s : ℤ) + t - N| < K := by
      rw [abs_lt]
      constructor <;> omega
    have h0 := Int.eq_zero_of_abs_lt_dvd hd habs
    omega
  · intro h
    have : (s : ℤ) + t - N = 0 := by omega
    rw [this]
    exact dvd_zero _

end DigitsError

/-- **`dg_convolution`** (module M3): inversion on `ℤ/K`. -/
theorem dg_convolution_of : dg_convolution := by
  intro F N K S hK hNK hS
  have key := Fourier.kernel_sum K hK (Icc 1 N) S F (fun _ => (1 : ℂ))
    (fun m k => e ((m : ℝ) * ((k : ℝ) / K)))
    (fun a k => e ((a : ℝ) * ((k : ℝ) / K)))
    (fun k => e (-((N : ℝ) * ((k : ℝ) / K))))
    (fun m a => ((m : ℤ) + a - N))
    (by
      intro m a k
      rw [← Fourier.e_add, ← Fourier.e_add]
      congr 1
      push_cast
      ring)
  have hrhs : ∑ ℓ ∈ range K, expSum F N ((ℓ : ℝ) / K) *
        (∑ a ∈ S, e ((a : ℝ) * ((ℓ : ℝ) / K))) * e (-((N : ℝ) * ((ℓ : ℝ) / K))) =
      ∑ ℓ ∈ range K, (∑ s ∈ Icc 1 N, F s * e ((s : ℝ) * ((ℓ : ℝ) / K))) *
        (∑ t ∈ S, (1 : ℂ) * e ((t : ℝ) * ((ℓ : ℝ) / K))) * e (-((N : ℝ) * ((ℓ : ℝ) / K))) := by
    refine sum_congr rfl fun ℓ _ => ?_
    simp only [expSum, one_mul]
  rw [hrhs, key, Finset.mul_sum, Finset.sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have htN : t < N := hS t ht
  rw [Finset.sum_eq_single (N - t)]
  · have hmem : N - t ∈ Icc 1 N := by
      rw [mem_Icc]
      omega
    have hd : (K : ℤ) ∣ (((N - t : ℕ) : ℤ) + t - N) := by
      have : ((N - t : ℕ) : ℤ) + t - N = 0 := by omega
      rw [this]
      exact dvd_zero _
    rw [if_pos hd]
    ring
  · intro s hs hne
    have hnd : ¬ ((K : ℤ) ∣ ((s : ℤ) + t - N)) := by
      intro hd
      have := (DigitsError.conv_dvd_iff hNK hs htN).mp hd
      apply hne
      omega
    rw [if_neg hnd]
    ring
  · intro hnot
    exfalso
    apply hnot
    rw [mem_Icc]
    omega

end Goldbach
