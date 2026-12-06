import Goldbach.Defs3
import Goldbach.Fourier

/-!
# Goldbach.Energy: energy inequalities for pair counts, and the energy bounds for exceptional sets

Deliverables (namespace `Goldbach`):

* `energy_sum_core`, `energy_diff_core`.  For `f g : ℕ → ℂ` whose exponential sums differ by at
  most `B` at every real `α`, and every finite set `A` of targets,
  `(∑_{n ∈ A} ‖addCount f f N n - addCount g g N n‖)⁴ ≤ B² · ‖f - g‖₂² · (‖f + g‖₂²)² · E(A)`
  for `A ⊆ [1, 2N]`, and the same for `subCount` and `A ⊆ [1, N]` with `2 (‖f‖₂² + ‖g‖₂²)` in
  place of `‖f + g‖₂²`.  `E(A)` is Mathlib's `Finset.addEnergy A A`, the number of
  `((a₁, a₂), (b₁, b₂)) ∈ (A × A) × (A × A)` with `a₁ + b₁ = a₂ + b₂`.
* `energy_sum_core_points`, `energy_diff_core_points`: the same conclusions with the hypothesis
  only at the points `k / (4N + 1)`, `k ≤ 4N` (resp. `k / (2N + 1)`, `k ≤ 2N`).
* `sumEnergyBound_of : SumPackage → SumEnergyBound` and
  `diffEnergyBound_of : DiffPackage → DiffEnergyBound`.

All auxiliary lemmas live in the namespace `Goldbach.Energy`.

Method for the core inequalities.  Fix `M` with `2N < M` and `2a < M` for `a ∈ A`, and the
points `k / M`, `k < M`.  Write `F`, `G` for the two exponential sums at these points.

* Inversion (`Goldbach.Fourier.addCount_inversion`): `M · Δ(n) = ∑_k V_k e(-nk/M)` with
  `V = F² - G²`, so `‖V_k‖ = ‖F_k - G_k‖ ‖F_k + G_k‖`.  For differences
  (`subCount_inversion`) `V = |F|² - |G|²`, `‖V_k‖ ≤ ‖F_k - G_k‖ (‖F_k‖ + ‖G_k‖)`, and the
  identity is conjugated to get the same kernel `e(-nk/M)`.
* Duality (`energy_assemble`): choose `ε_n` with `‖ε_n‖ ≤ 1`, `ε_n Δ(n) = ‖Δ(n)‖`
  (`exists_phase`).  Then `M ∑_{n ∈ A} ‖Δ(n)‖ = ∑_k V_k K_k` with the dual sum
  `K_k = ∑_{n ∈ A} ε_n e(-nk/M)` (`dualSum`).
* Cauchy–Schwarz twice (`holder_four`):
  `(∑ d σ κ)⁴ ≤ B² (∑ d²) (∑ σ²)² (∑ κ⁴)` when `0 ≤ d ≤ B`.
* Fourth moment (`fourth_moment_le`): `∑_k ‖K_k‖⁴ ≤ M · E(A)`.  Expand `K² · conj K²` with
  `Goldbach.Fourier.kernel_sum`; the surviving quadruples have `a + b ≡ c + d (mod M)`, which is
  an equality because `a + b, c + d < M`.
* Parseval (`Goldbach.Fourier.parseval_expSum`) for `F - G`, `F + G`, `F`, `G`.  The powers of `M`
  cancel: `M⁴` on the left against `M · M² · M` on the right.

The energy bounds.  Given `X ≥ 3` and `A` inside the exceptional set, take `N = 2X` (sums) or
`N = 4X` (differences).  If `N ≥ N₀` the package supplies `g`; every `n ∈ A` has a gap `N/8`,
so `(|A| N / 8)⁴ ≤ (C N^{3/4} log^B N)² (4 C N log N)³ E(A)`, that is
`|A|⁴ ≤ 262144 C⁵ √N (log N)^{2B+3} E(A)` (`card_le_of_gap`).  If `N < N₀` then `|A| ≤ X + 1 ≤ N₀`
and `E(A) ≥ |A|²` (`card_small`).  Constants: `524288 C⁵ + N₀²` for sums and
`524288 · 2^{2B+3} C⁵ + N₀²` for differences, both with the exponent `2B + 3` of `log (2X)`.
-/

namespace Goldbach

open Finset

namespace Energy

open Goldbach.Fourier

/-! ## Elementary inequalities -/

/-- Cauchy–Schwarz twice: `(∑ d σ κ)⁴ ≤ B² (∑ d²) (∑ σ²)² (∑ κ⁴)` when `0 ≤ d ≤ B`. -/
lemma holder_four {ι : Type*} (s : Finset ι) (d σ κ : ι → ℝ) (B : ℝ)
    (hd0 : ∀ i ∈ s, 0 ≤ d i) (hdB : ∀ i ∈ s, d i ≤ B) :
    (∑ i ∈ s, d i * σ i * κ i) ^ 4 ≤
      B ^ 2 * (∑ i ∈ s, d i ^ 2) * (∑ i ∈ s, σ i ^ 2) ^ 2 * ∑ i ∈ s, κ i ^ 4 := by
  have h1 : (∑ i ∈ s, d i * σ i * κ i) ^ 2 ≤
      (∑ i ∈ s, σ i ^ 2) * ∑ i ∈ s, (d i * κ i) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq s σ (fun i => d i * κ i)
    have e1 : ∑ i ∈ s, d i * σ i * κ i = ∑ i ∈ s, σ i * (d i * κ i) :=
      sum_congr rfl fun i _ => by ring
    rw [e1]
    exact h
  have h2 : (∑ i ∈ s, (d i * κ i) ^ 2) ^ 2 ≤
      (∑ i ∈ s, (d i ^ 2) ^ 2) * ∑ i ∈ s, (κ i ^ 2) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun i => d i ^ 2) (fun i => κ i ^ 2)
    have e1 : ∑ i ∈ s, (d i * κ i) ^ 2 = ∑ i ∈ s, d i ^ 2 * κ i ^ 2 :=
      sum_congr rfl fun i _ => by ring
    rw [e1]
    exact h
  have h3 : ∑ i ∈ s, (d i ^ 2) ^ 2 ≤ B ^ 2 * ∑ i ∈ s, d i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h : d i ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hd0 i hi) (hdB i hi) 2
    calc (d i ^ 2) ^ 2 = d i ^ 2 * d i ^ 2 := by ring
      _ ≤ B ^ 2 * d i ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have h4 : ∑ i ∈ s, (κ i ^ 2) ^ 2 = ∑ i ∈ s, κ i ^ 4 :=
    sum_congr rfl fun i _ => by ring
  have hκ0 : 0 ≤ ∑ i ∈ s, (κ i ^ 2) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  calc (∑ i ∈ s, d i * σ i * κ i) ^ 4
      = ((∑ i ∈ s, d i * σ i * κ i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, σ i ^ 2) * ∑ i ∈ s, (d i * κ i) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, σ i ^ 2) ^ 2 * (∑ i ∈ s, (d i * κ i) ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, σ i ^ 2) ^ 2 * ((∑ i ∈ s, (d i ^ 2) ^ 2) * ∑ i ∈ s, (κ i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ ≤ (∑ i ∈ s, σ i ^ 2) ^ 2 * ((B ^ 2 * ∑ i ∈ s, d i ^ 2) * ∑ i ∈ s, (κ i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hκ0) (sq_nonneg _)
    _ = B ^ 2 * (∑ i ∈ s, d i ^ 2) * (∑ i ∈ s, σ i ^ 2) ^ 2 * ∑ i ∈ s, κ i ^ 4 := by
        rw [h4]
        ring

/-- A phase: `u` with `‖u‖ ≤ 1` and `u * z = ‖z‖`. -/
lemma exists_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u * z = ((‖z‖ : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [norm_zero]
      exact zero_le_one
    · rw [hz, norm_zero, Complex.ofReal_zero, mul_zero]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hnc : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    refine ⟨(starRingEnd ℂ) z / ((‖z‖ : ℝ) : ℂ), ?_, ?_⟩
    · have h1 : ‖(starRingEnd ℂ) z / ((‖z‖ : ℝ) : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hn]
      exact h1.le
    · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hnc, mul_one]

/-- `| |z|² - |w|² | ≤ |z - w| (|z| + |w|)`. -/
lemma norm_mul_conj_sub_le (z w : ℂ) :
    ‖z * (starRingEnd ℂ) z - w * (starRingEnd ℂ) w‖ ≤ ‖z - w‖ * (‖z‖ + ‖w‖) := by
  have hz : z * (starRingEnd ℂ) z - w * (starRingEnd ℂ) w = ((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_pow]
  have h1 : ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) := by ring
  have h0 : 0 ≤ ‖z‖ + ‖w‖ := add_nonneg (norm_nonneg z) (norm_nonneg w)
  rw [hz, Complex.norm_real, Real.norm_eq_abs, h1, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le z w) h0

lemma expSum_sub (f g : ℕ → ℂ) (N : ℕ) (α : ℝ) :
    expSum (fun m => f m - g m) N α = expSum f N α - expSum g N α := by
  unfold expSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  ring

/-- `∑ ‖f - g‖² ≤ 2 (∑ ‖f‖² + ∑ ‖g‖²)`. -/
lemma sum_norm_sub_sq_le (f g : ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ Icc 1 N, ‖f m - g m‖ ^ 2 ≤
      2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun m _ => ?_
  have h1 : ‖f m - g m‖ ^ 2 ≤ (‖f m‖ + ‖g m‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f m) (g m)) 2
  nlinarith [sq_nonneg (‖f m‖ - ‖g m‖)]

/-- `∑ ‖f + g‖² ≤ 2 (∑ ‖f‖² + ∑ ‖g‖²)`. -/
lemma sum_norm_add_sq_le (f g : ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ Icc 1 N, ‖f m + g m‖ ^ 2 ≤
      2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun m _ => norm_add_sq_le_two (f m) (g m)

/-! ## The dual sum and its fourth moment -/

/-- The dual exponential sum `∑_{n ∈ A} ε_n e(-n k / M)`. -/
noncomputable def dualSum (M : ℕ) (A : Finset ℕ) (ε : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ n ∈ A, ε n * e (-((n : ℝ) * ((k : ℝ) / M)))

lemma dualSum_mul_self (M : ℕ) (A : Finset ℕ) (ε : ℕ → ℂ) (k : ℕ) :
    dualSum M A ε k * dualSum M A ε k =
      ∑ s ∈ A ×ˢ A, ε s.1 * ε s.2 *
        (e (-((s.1 : ℝ) * ((k : ℝ) / M))) * e (-((s.2 : ℝ) * ((k : ℝ) / M)))) := by
  unfold dualSum
  rw [sum_mul_sum, ← sum_product']
  refine sum_congr rfl fun s _ => ?_
  ring

/-- `‖K_k‖⁴ = K_k² · conj (K_k²)`, expanded over `A × A` twice. -/
lemma norm_dualSum_pow_four (M : ℕ) (A : Finset ℕ) (ε : ℕ → ℂ) (k : ℕ) :
    ((‖dualSum M A ε k‖ ^ 4 : ℝ) : ℂ) =
      (∑ s ∈ A ×ˢ A, ε s.1 * ε s.2 *
        (e (-((s.1 : ℝ) * ((k : ℝ) / M))) * e (-((s.2 : ℝ) * ((k : ℝ) / M))))) *
      (∑ t ∈ A ×ˢ A, (starRingEnd ℂ) (ε t.1 * ε t.2) *
        (starRingEnd ℂ)
          (e (-((t.1 : ℝ) * ((k : ℝ) / M))) * e (-((t.2 : ℝ) * ((k : ℝ) / M))))) * 1 := by
  have h2 : ∑ t ∈ A ×ˢ A, (starRingEnd ℂ) (ε t.1 * ε t.2) *
        (starRingEnd ℂ)
          (e (-((t.1 : ℝ) * ((k : ℝ) / M))) * e (-((t.2 : ℝ) * ((k : ℝ) / M)))) =
      (starRingEnd ℂ) (dualSum M A ε k * dualSum M A ε k) := by
    rw [dualSum_mul_self, map_sum]
    refine sum_congr rfl fun t _ => ?_
    exact (map_mul _ _ _).symm
  have h4 : ‖dualSum M A ε k‖ ^ 4 = (‖dualSum M A ε k‖ * ‖dualSum M A ε k‖) ^ 2 := by ring
  rw [h2, ← dualSum_mul_self M A ε k, mul_one, Complex.mul_conj', norm_mul, h4,
    Complex.ofReal_pow]

/-- The fourth moment of the dual sum over the `M` points is at most `M` times the additive
energy of `A`, provided sums of two elements of `A` do not wrap around modulo `M`. -/
lemma fourth_moment_le (M : ℕ) (hM : 0 < M) (A : Finset ℕ) (hA : ∀ a ∈ A, 2 * a < M)
    (ε : ℕ → ℂ) (hε : ∀ a ∈ A, ‖ε a‖ ≤ 1) :
    ∑ k ∈ range M, ‖dualSum M A ε k‖ ^ 4 ≤ (M : ℝ) * (Finset.addEnergy A A : ℝ) := by
  have key := kernel_sum M hM (A ×ˢ A) (A ×ˢ A)
    (fun s : ℕ × ℕ => ε s.1 * ε s.2)
    (fun t : ℕ × ℕ => (starRingEnd ℂ) (ε t.1 * ε t.2))
    (fun (s : ℕ × ℕ) (k : ℕ) =>
      e (-((s.1 : ℝ) * ((k : ℝ) / M))) * e (-((s.2 : ℝ) * ((k : ℝ) / M))))
    (fun (t : ℕ × ℕ) (k : ℕ) => (starRingEnd ℂ)
      (e (-((t.1 : ℝ) * ((k : ℝ) / M))) * e (-((t.2 : ℝ) * ((k : ℝ) / M)))))
    (fun _ => 1)
    (fun s t => ((t.1 : ℤ) + (t.2 : ℤ)) - ((s.1 : ℤ) + (s.2 : ℤ))) (by
      intro s t k
      show e (-((s.1 : ℝ) * ((k : ℝ) / M))) * e (-((s.2 : ℝ) * ((k : ℝ) / M))) *
          (starRingEnd ℂ)
            (e (-((t.1 : ℝ) * ((k : ℝ) / M))) * e (-((t.2 : ℝ) * ((k : ℝ) / M)))) * 1 =
        e (((((t.1 : ℤ) + (t.2 : ℤ)) - ((s.1 : ℤ) + (s.2 : ℤ)) : ℤ) : ℝ) * k / M)
      rw [mul_one, map_mul, conj_e, conj_e, ← e_add, ← e_add, ← e_add]
      congr 1
      push_cast
      ring)
  have hsum : ((∑ k ∈ range M, ‖dualSum M A ε k‖ ^ 4 : ℝ) : ℂ) =
      ∑ s ∈ A ×ˢ A, ∑ t ∈ A ×ˢ A, ε s.1 * ε s.2 * (starRingEnd ℂ) (ε t.1 * ε t.2) *
        (if (M : ℤ) ∣ ((t.1 : ℤ) + (t.2 : ℤ)) - ((s.1 : ℤ) + (s.2 : ℤ)) then (M : ℂ)
          else 0) := by
    rw [Complex.ofReal_sum]
    calc ∑ k ∈ range M, ((‖dualSum M A ε k‖ ^ 4 : ℝ) : ℂ)
        = ∑ k ∈ range M, (∑ s ∈ A ×ˢ A, ε s.1 * ε s.2 *
            (e (-((s.1 : ℝ) * ((k : ℝ) / M))) * e (-((s.2 : ℝ) * ((k : ℝ) / M))))) *
          (∑ t ∈ A ×ˢ A, (starRingEnd ℂ) (ε t.1 * ε t.2) *
            (starRingEnd ℂ)
              (e (-((t.1 : ℝ) * ((k : ℝ) / M))) * e (-((t.2 : ℝ) * ((k : ℝ) / M))))) * 1 :=
          sum_congr rfl fun k _ => norm_dualSum_pow_four M A ε k
      _ = _ := key
  have hnorm : ‖∑ s ∈ A ×ˢ A, ∑ t ∈ A ×ˢ A, ε s.1 * ε s.2 * (starRingEnd ℂ) (ε t.1 * ε t.2) *
        (if (M : ℤ) ∣ ((t.1 : ℤ) + (t.2 : ℤ)) - ((s.1 : ℤ) + (s.2 : ℤ)) then (M : ℂ)
          else 0)‖ ≤
      ∑ s ∈ A ×ˢ A, ∑ t ∈ A ×ˢ A, (if s.1 + s.2 = t.1 + t.2 then (M : ℝ) else 0) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
    rw [mem_product] at hs ht
    have h1 := hA _ hs.1
    have h2 := hA _ hs.2
    have h3 := hA _ ht.1
    have h4 := hA _ ht.2
    by_cases h : s.1 + s.2 = t.1 + t.2
    · have hdvd : (M : ℤ) ∣ ((t.1 : ℤ) + (t.2 : ℤ)) - ((s.1 : ℤ) + (s.2 : ℤ)) := by
        have h0 : ((t.1 : ℤ) + (t.2 : ℤ)) - ((s.1 : ℤ) + (s.2 : ℤ)) = 0 := by omega
        rw [h0]
        exact dvd_zero _
      have ha : ‖ε s.1 * ε s.2‖ ≤ 1 := by
        rw [norm_mul]
        exact mul_le_one₀ (hε _ hs.1) (norm_nonneg _) (hε _ hs.2)
      have hb : ‖ε t.1 * ε t.2‖ ≤ 1 := by
        rw [norm_mul]
        exact mul_le_one₀ (hε _ ht.1) (norm_nonneg _) (hε _ ht.2)
      have hab : ‖ε s.1 * ε s.2‖ * ‖ε t.1 * ε t.2‖ ≤ 1 :=
        mul_le_one₀ ha (norm_nonneg _) hb
      rw [if_pos h, if_pos hdvd, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      calc ‖ε s.1 * ε s.2‖ * ‖ε t.1 * ε t.2‖ * (M : ℝ) ≤ 1 * (M : ℝ) :=
            mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg M)
        _ = (M : ℝ) := one_mul _
    · have hnd : ¬ (M : ℤ) ∣ ((t.1 : ℤ) + (t.2 : ℤ)) - ((s.1 : ℤ) + (s.2 : ℤ)) := by
        intro hdvd
        have h0 : ((t.1 : ℤ) + (t.2 : ℤ)) - ((s.1 : ℤ) + (s.2 : ℤ)) = 0 := by
          apply Int.eq_zero_of_abs_lt_dvd hdvd
          rw [abs_lt]
          constructor <;> omega
        omega
      rw [if_neg h, if_neg hnd, mul_zero, norm_zero]
  have hE : ((Finset.addEnergy A A : ℕ) : ℝ) =
      ∑ s ∈ A ×ˢ A, ∑ t ∈ A ×ˢ A, (if s.1 + s.2 = t.1 + t.2 then (1 : ℝ) else 0) := by
    have h := Finset.sum_product (A ×ˢ A) (A ×ˢ A)
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => if x.1.1 + x.1.2 = x.2.1 + x.2.2 then (1 : ℝ) else 0)
    rw [Finset.addEnergy_eq_card_filter, Finset.natCast_card_filter]
    exact h
  have h0 : (0 : ℝ) ≤ ∑ k ∈ range M, ‖dualSum M A ε k‖ ^ 4 :=
    sum_nonneg fun k _ => pow_nonneg (norm_nonneg _) 4
  calc ∑ k ∈ range M, ‖dualSum M A ε k‖ ^ 4
      = ‖((∑ k ∈ range M, ‖dualSum M A ε k‖ ^ 4 : ℝ) : ℂ)‖ :=
        (Complex.norm_of_nonneg h0).symm
    _ ≤ ∑ s ∈ A ×ˢ A, ∑ t ∈ A ×ˢ A, (if s.1 + s.2 = t.1 + t.2 then (M : ℝ) else 0) := by
        rw [hsum]
        exact hnorm
    _ = (M : ℝ) * (Finset.addEnergy A A : ℝ) := by
        rw [hE, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [mul_ite, mul_one, mul_zero]

/-! ## The generic energy inequality -/

/-- The generic energy inequality.  If `M · c n` is the transform of `V` at every `n ∈ A`,
`‖V k‖ ≤ d k · σ k` with `0 ≤ d k ≤ B`, and the mean squares of `d` and `σ` over the `M` points
are at most `M · LD` and `M · LS`, then `(∑_{n ∈ A} ‖c n‖)⁴ ≤ B² · LD · LS² · E(A)`. -/
lemma energy_assemble (M : ℕ) (hM : 0 < M) (A : Finset ℕ) (hA : ∀ a ∈ A, 2 * a < M)
    (c V : ℕ → ℂ) (d σ : ℕ → ℝ) (B LD LS : ℝ)
    (hinv : ∀ n ∈ A, (M : ℂ) * c n = ∑ k ∈ range M, V k * e (-((n : ℝ) * ((k : ℝ) / M))))
    (hV : ∀ k ∈ range M, ‖V k‖ ≤ d k * σ k)
    (hd0 : ∀ k ∈ range M, 0 ≤ d k) (hdB : ∀ k ∈ range M, d k ≤ B)
    (hD : ∑ k ∈ range M, d k ^ 2 ≤ (M : ℝ) * LD)
    (hS : ∑ k ∈ range M, σ k ^ 2 ≤ (M : ℝ) * LS) :
    (∑ n ∈ A, ‖c n‖) ^ 4 ≤ B ^ 2 * LD * LS ^ 2 * (Finset.addEnergy A A : ℝ) := by
  choose ε hε1 hε2 using fun n => exists_phase (c n)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hid : (((M : ℝ) * ∑ n ∈ A, ‖c n‖ : ℝ) : ℂ) =
      ∑ k ∈ range M, V k * dualSum M A ε k := by
    calc (((M : ℝ) * ∑ n ∈ A, ‖c n‖ : ℝ) : ℂ)
        = ∑ n ∈ A, ε n * ((M : ℂ) * c n) := by
          rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
          refine sum_congr rfl fun n _ => ?_
          rw [← hε2 n, Complex.ofReal_natCast]
          ring
      _ = ∑ n ∈ A, ∑ k ∈ range M, V k * (ε n * e (-((n : ℝ) * ((k : ℝ) / M)))) := by
          refine sum_congr rfl fun n hn => ?_
          rw [hinv n hn, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          ring
      _ = ∑ k ∈ range M, ∑ n ∈ A, V k * (ε n * e (-((n : ℝ) * ((k : ℝ) / M)))) := sum_comm
      _ = ∑ k ∈ range M, V k * dualSum M A ε k := by
          refine sum_congr rfl fun k _ => ?_
          unfold dualSum
          rw [mul_sum]
  have h0 : (0 : ℝ) ≤ (M : ℝ) * ∑ n ∈ A, ‖c n‖ :=
    mul_nonneg hMr.le (sum_nonneg fun n _ => norm_nonneg _)
  have hle : (M : ℝ) * ∑ n ∈ A, ‖c n‖ ≤ ∑ k ∈ range M, d k * σ k * ‖dualSum M A ε k‖ := by
    calc (M : ℝ) * ∑ n ∈ A, ‖c n‖ = ‖(((M : ℝ) * ∑ n ∈ A, ‖c n‖ : ℝ) : ℂ)‖ :=
          (Complex.norm_of_nonneg h0).symm
      _ = ‖∑ k ∈ range M, V k * dualSum M A ε k‖ := by rw [hid]
      _ ≤ ∑ k ∈ range M, ‖V k * dualSum M A ε k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range M, d k * σ k * ‖dualSum M A ε k‖ := by
          refine sum_le_sum fun k hk => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hV k hk) (norm_nonneg _)
  have hH := holder_four (range M) d σ (fun k => ‖dualSum M A ε k‖) B hd0 hdB
  have hK := fourth_moment_le M hM A hA ε (fun a _ => hε1 a)
  have hSd0 : (0 : ℝ) ≤ ∑ k ∈ range M, d k ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have hSs0 : (0 : ℝ) ≤ ∑ k ∈ range M, σ k ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have hE0 : (0 : ℝ) ≤ (M : ℝ) * (Finset.addEnergy A A : ℝ) :=
    mul_nonneg hMr.le (Nat.cast_nonneg _)
  have ha : B ^ 2 * ∑ k ∈ range M, d k ^ 2 ≤ B ^ 2 * ((M : ℝ) * LD) :=
    mul_le_mul_of_nonneg_left hD (sq_nonneg B)
  have hb : (∑ k ∈ range M, σ k ^ 2) ^ 2 ≤ ((M : ℝ) * LS) ^ 2 := pow_le_pow_left₀ hSs0 hS 2
  have hab : B ^ 2 * (∑ k ∈ range M, d k ^ 2) * (∑ k ∈ range M, σ k ^ 2) ^ 2 ≤
      B ^ 2 * ((M : ℝ) * LD) * ((M : ℝ) * LS) ^ 2 :=
    mul_le_mul ha hb (sq_nonneg _) (le_trans (mul_nonneg (sq_nonneg B) hSd0) ha)
  have hmain : (M : ℝ) ^ 4 * (∑ n ∈ A, ‖c n‖) ^ 4 ≤
      (M : ℝ) ^ 4 * (B ^ 2 * LD * LS ^ 2 * (Finset.addEnergy A A : ℝ)) := by
    calc (M : ℝ) ^ 4 * (∑ n ∈ A, ‖c n‖) ^ 4 = ((M : ℝ) * ∑ n ∈ A, ‖c n‖) ^ 4 := by ring
      _ ≤ (∑ k ∈ range M, d k * σ k * ‖dualSum M A ε k‖) ^ 4 := pow_le_pow_left₀ h0 hle 4
      _ ≤ B ^ 2 * (∑ k ∈ range M, d k ^ 2) * (∑ k ∈ range M, σ k ^ 2) ^ 2 *
            ∑ k ∈ range M, ‖dualSum M A ε k‖ ^ 4 := hH
      _ ≤ B ^ 2 * (∑ k ∈ range M, d k ^ 2) * (∑ k ∈ range M, σ k ^ 2) ^ 2 *
            ((M : ℝ) * (Finset.addEnergy A A : ℝ)) :=
          mul_le_mul_of_nonneg_left hK
            (mul_nonneg (mul_nonneg (sq_nonneg B) hSd0) (sq_nonneg _))
      _ ≤ B ^ 2 * ((M : ℝ) * LD) * ((M : ℝ) * LS) ^ 2 *
            ((M : ℝ) * (Finset.addEnergy A A : ℝ)) := mul_le_mul_of_nonneg_right hab hE0
      _ = (M : ℝ) ^ 4 * (B ^ 2 * LD * LS ^ 2 * (Finset.addEnergy A A : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmain (pow_pos hMr 4)

/-! ## Sums and differences at the points `k / M` -/

/-- Parseval for `F - G` at the `M` points. -/
lemma sum_norm_expSum_sub_sq (f g : ℕ → ℂ) (N M : ℕ) (hNM : N < M) :
    ∑ k ∈ range M, ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖ ^ 2 ≤
      (M : ℝ) * ∑ m ∈ Icc 1 N, ‖f m - g m‖ ^ 2 := by
  have h := parseval_expSum (fun m => f m - g m) N M hNM
  have h' : ∑ k ∈ range M, ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖ ^ 2 =
      ∑ k ∈ range M, ‖expSum (fun m => f m - g m) N ((k : ℝ) / M)‖ ^ 2 :=
    sum_congr rfl fun k _ => by rw [expSum_sub]
  exact le_of_eq (h'.trans h)

/-- Parseval for `F + G` at the `M` points. -/
lemma sum_norm_expSum_add_sq (f g : ℕ → ℂ) (N M : ℕ) (hNM : N < M) :
    ∑ k ∈ range M, ‖expSum f N ((k : ℝ) / M) + expSum g N ((k : ℝ) / M)‖ ^ 2 ≤
      (M : ℝ) * ∑ m ∈ Icc 1 N, ‖f m + g m‖ ^ 2 := by
  have h := parseval_expSum (fun m => f m + g m) N M hNM
  have h' : ∑ k ∈ range M, ‖expSum f N ((k : ℝ) / M) + expSum g N ((k : ℝ) / M)‖ ^ 2 =
      ∑ k ∈ range M, ‖expSum (fun m => f m + g m) N ((k : ℝ) / M)‖ ^ 2 :=
    sum_congr rfl fun k _ => by rw [expSum_add]
  exact le_of_eq (h'.trans h)

/-- The energy inequality for sums, for any `M > 2N` such that `2a < M` on `A`, with the
hypothesis only at the points `k / M`, `k < M`. -/
lemma sum_energy_core (f g : ℕ → ℂ) (N M : ℕ) (B : ℝ) (hNM : 2 * N < M)
    (hB : ∀ k ∈ range M, ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖ ≤ B)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 2 * a < M) :
    (∑ n ∈ A, ‖addCount f f N n - addCount g g N n‖) ^ 4 ≤
      B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m - g m‖ ^ 2) * (∑ m ∈ Icc 1 N, ‖f m + g m‖ ^ 2) ^ 2 *
        (Finset.addEnergy A A : ℝ) := by
  have hM : 0 < M := by omega
  have hinv : ∀ n ∈ A, (M : ℂ) * (addCount f f N n - addCount g g N n) =
      ∑ k ∈ range M, (expSum f N ((k : ℝ) / M) ^ 2 - expSum g N ((k : ℝ) / M) ^ 2) *
        e (-((n : ℝ) * ((k : ℝ) / M))) := by
    intro n hn
    have hn' : n < M := by
      have h := hA n hn
      omega
    rw [mul_sub, ← addCount_inversion f N M n hNM hn', ← addCount_inversion g N M n hNM hn',
      ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hV : ∀ k ∈ range M, ‖expSum f N ((k : ℝ) / M) ^ 2 - expSum g N ((k : ℝ) / M) ^ 2‖ ≤
      ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖ *
        ‖expSum f N ((k : ℝ) / M) + expSum g N ((k : ℝ) / M)‖ := by
    intro k _
    rw [← norm_mul]
    apply le_of_eq
    congr 1
    ring
  exact energy_assemble M hM A hA (fun n => addCount f f N n - addCount g g N n)
    (fun k => expSum f N ((k : ℝ) / M) ^ 2 - expSum g N ((k : ℝ) / M) ^ 2)
    (fun k => ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖)
    (fun k => ‖expSum f N ((k : ℝ) / M) + expSum g N ((k : ℝ) / M)‖) B
    (∑ m ∈ Icc 1 N, ‖f m - g m‖ ^ 2) (∑ m ∈ Icc 1 N, ‖f m + g m‖ ^ 2)
    hinv hV (fun k _ => norm_nonneg _) hB
    (sum_norm_expSum_sub_sq f g N M (by omega)) (sum_norm_expSum_add_sq f g N M (by omega))

/-- The energy inequality for differences, for any `M > 2N`, with the hypothesis only at the
points `k / M`, `k < M`. -/
lemma diff_energy_core (f g : ℕ → ℂ) (N M : ℕ) (B : ℝ) (hNM : 2 * N < M)
    (hB : ∀ k ∈ range M, ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖ ≤ B)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    (∑ h ∈ A, ‖subCount f f N h - subCount g g N h‖) ^ 4 ≤
      B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m - g m‖ ^ 2) *
        (2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) ^ 2 *
        (Finset.addEnergy A A : ℝ) := by
  have hM : 0 < M := by omega
  have hA' : ∀ a ∈ A, 2 * a < M := by
    intro a ha
    have h := mem_Icc.mp (hA ha)
    omega
  have hinv : ∀ h ∈ A, (M : ℂ) * (starRingEnd ℂ) (subCount f f N h - subCount g g N h) =
      ∑ k ∈ range M,
        (starRingEnd ℂ)
          (expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) -
            expSum g N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum g N ((k : ℝ) / M))) *
        e (-((h : ℝ) * ((k : ℝ) / M))) := by
    intro h hh
    have hh' : h ≤ N := (mem_Icc.mp (hA hh)).2
    have h1 : (M : ℂ) * (subCount f f N h - subCount g g N h) =
        ∑ k ∈ range M,
          (expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) -
            expSum g N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum g N ((k : ℝ) / M))) *
          e ((h : ℝ) * ((k : ℝ) / M)) := by
      rw [mul_sub, ← subCount_inversion f N M h hNM hh', ← subCount_inversion g N M h hNM hh',
        ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [map_mul, Complex.conj_natCast, map_sum] at h2
    rw [h2]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, conj_e]
  have hV : ∀ k ∈ range M,
      ‖(starRingEnd ℂ)
          (expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) -
            expSum g N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum g N ((k : ℝ) / M)))‖ ≤
        ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖ *
          (‖expSum f N ((k : ℝ) / M)‖ + ‖expSum g N ((k : ℝ) / M)‖) := by
    intro k _
    rw [Complex.norm_conj]
    exact norm_mul_conj_sub_le _ _
  have hS : ∑ k ∈ range M, (‖expSum f N ((k : ℝ) / M)‖ + ‖expSum g N ((k : ℝ) / M)‖) ^ 2 ≤
      (M : ℝ) * (2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) := by
    calc ∑ k ∈ range M, (‖expSum f N ((k : ℝ) / M)‖ + ‖expSum g N ((k : ℝ) / M)‖) ^ 2
        ≤ ∑ k ∈ range M,
            2 * (‖expSum f N ((k : ℝ) / M)‖ ^ 2 + ‖expSum g N ((k : ℝ) / M)‖ ^ 2) := by
          refine sum_le_sum fun k _ => ?_
          nlinarith [sq_nonneg (‖expSum f N ((k : ℝ) / M)‖ - ‖expSum g N ((k : ℝ) / M)‖)]
      _ = 2 * ((M : ℝ) * ∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + (M : ℝ) * ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
          rw [← mul_sum, sum_add_distrib, parseval_expSum f N M (by omega),
            parseval_expSum g N M (by omega)]
      _ = (M : ℝ) * (2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) := by ring
  have key := energy_assemble M hM A hA'
    (fun h => (starRingEnd ℂ) (subCount f f N h - subCount g g N h))
    (fun k => (starRingEnd ℂ)
      (expSum f N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum f N ((k : ℝ) / M)) -
        expSum g N ((k : ℝ) / M) * (starRingEnd ℂ) (expSum g N ((k : ℝ) / M))))
    (fun k => ‖expSum f N ((k : ℝ) / M) - expSum g N ((k : ℝ) / M)‖)
    (fun k => ‖expSum f N ((k : ℝ) / M)‖ + ‖expSum g N ((k : ℝ) / M)‖) B
    (∑ m ∈ Icc 1 N, ‖f m - g m‖ ^ 2)
    (2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2))
    hinv hV (fun k _ => norm_nonneg _) hB
    (sum_norm_expSum_sub_sq f g N M (by omega)) hS
  have hc : ∑ h ∈ A, ‖subCount f f N h - subCount g g N h‖ =
      ∑ h ∈ A, ‖(starRingEnd ℂ) (subCount f f N h - subCount g g N h)‖ :=
    sum_congr rfl fun h _ => (Complex.norm_conj _).symm
  rw [hc]
  exact key

/-! ## Arithmetic for the energy bounds -/

/-- `(N^{3/4})² = N √N`. -/
lemma rpow_three_quarters_sq (N : ℝ) (hN : 0 < N) :
    (N ^ (3 / 4 : ℝ)) ^ 2 = N * Real.sqrt N := by
  have h : (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1 / 2 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, Real.sqrt_eq_rpow, h, Real.rpow_add hN,
    Real.rpow_one]

/-- The arithmetic of the large case:
`(m N / 8)⁴ ≤ (C N^{3/4} L^B)² (4 C N L)³ E` gives `m⁴ ≤ 262144 C⁵ √N L^{2B+3} E`. -/
lemma card_pow_four_le (m N C L E : ℝ) (B : ℕ) (hN : 0 < N)
    (h : (m * (N / 8)) ^ 4 ≤
      (C * N ^ (3 / 4 : ℝ) * L ^ B) ^ 2 * (4 * (C * N * L)) * (4 * (C * N * L)) ^ 2 * E) :
    m ^ 4 ≤ 262144 * C ^ 5 * Real.sqrt N * L ^ (2 * B + 3) * E := by
  have h2 : (C * N ^ (3 / 4 : ℝ) * L ^ B) ^ 2 * (4 * (C * N * L)) * (4 * (C * N * L)) ^ 2 * E =
      N ^ 4 * (64 * C ^ 5 * Real.sqrt N * L ^ (2 * B + 3) * E) := by
    have h3 : (C * N ^ (3 / 4 : ℝ) * L ^ B) ^ 2 = C ^ 2 * (N * Real.sqrt N) * L ^ (2 * B) := by
      rw [mul_pow, mul_pow, rpow_three_quarters_sq N hN, ← pow_mul, mul_comm B 2]
    rw [h3]
    ring
  have h4 : (m * (N / 8)) ^ 4 = N ^ 4 * (m ^ 4 / 4096) := by ring
  rw [h2, h4] at h
  have h5 : m ^ 4 / 4096 ≤ 64 * C ^ 5 * Real.sqrt N * L ^ (2 * B + 3) * E :=
    le_of_mul_le_mul_left h (pow_pos hN 4)
  linarith

/-- The large case: a gap `N/8` at every `n ∈ A` together with a core energy inequality bounds
`|A|⁴` by `262144 C⁵ √N (log N)^{2B+3} E(A)`. -/
lemma card_le_of_gap (N : ℕ) (hN : 1 ≤ N) (C : ℝ) (B : ℕ) (A : Finset ℕ) (c : ℕ → ℂ)
    (LD LS : ℝ) (hgap : ∀ n ∈ A, (N : ℝ) / 8 ≤ ‖c n‖)
    (hLD : LD ≤ 4 * (C * N * Real.log N)) (hLS0 : 0 ≤ LS)
    (hLS : LS ≤ 4 * (C * N * Real.log N))
    (hcore : (∑ n ∈ A, ‖c n‖) ^ 4 ≤
      (C * (N : ℝ) ^ (3 / 4 : ℝ) * Real.log N ^ B) ^ 2 * LD * LS ^ 2 *
        (Finset.addEnergy A A : ℝ)) :
    ((A.card : ℝ)) ^ 4 ≤
      262144 * C ^ 5 * Real.sqrt N * Real.log N ^ (2 * B + 3) *
        (Finset.addEnergy A A : ℝ) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hE0 : (0 : ℝ) ≤ (Finset.addEnergy A A : ℝ) := Nat.cast_nonneg _
  have hsum : (A.card : ℝ) * ((N : ℝ) / 8) ≤ ∑ n ∈ A, ‖c n‖ := by
    have h := Finset.card_nsmul_le_sum A (fun n => ‖c n‖) ((N : ℝ) / 8) hgap
    rwa [nsmul_eq_mul] at h
  have h0 : (0 : ℝ) ≤ (A.card : ℝ) * ((N : ℝ) / 8) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hNr.le (by norm_num))
  have h1 : ((A.card : ℝ) * ((N : ℝ) / 8)) ^ 4 ≤ (∑ n ∈ A, ‖c n‖) ^ 4 :=
    pow_le_pow_left₀ h0 hsum 4
  have hP0 : (0 : ℝ) ≤ 4 * (C * N * Real.log N) := hLS0.trans hLS
  have ha : (C * (N : ℝ) ^ (3 / 4 : ℝ) * Real.log N ^ B) ^ 2 * LD ≤
      (C * (N : ℝ) ^ (3 / 4 : ℝ) * Real.log N ^ B) ^ 2 * (4 * (C * N * Real.log N)) :=
    mul_le_mul_of_nonneg_left hLD (sq_nonneg _)
  have hb : LS ^ 2 ≤ (4 * (C * N * Real.log N)) ^ 2 := pow_le_pow_left₀ hLS0 hLS 2
  have hab : (C * (N : ℝ) ^ (3 / 4 : ℝ) * Real.log N ^ B) ^ 2 * LD * LS ^ 2 ≤
      (C * (N : ℝ) ^ (3 / 4 : ℝ) * Real.log N ^ B) ^ 2 * (4 * (C * N * Real.log N)) *
        (4 * (C * N * Real.log N)) ^ 2 :=
    mul_le_mul ha hb (sq_nonneg _) (mul_nonneg (sq_nonneg _) hP0)
  exact card_pow_four_le (A.card : ℝ) (N : ℝ) C (Real.log N) (Finset.addEnergy A A : ℝ) B hNr
    (h1.trans (hcore.trans (mul_le_mul_of_nonneg_right hab hE0)))

lemma one_le_log_two_mul (X : ℕ) (hX : 3 ≤ X) : 1 ≤ Real.log (2 * X) := by
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hpos : (0 : ℝ) < 2 * X := by linarith
  rw [Real.le_log_iff_exp_le hpos]
  have h3 := Real.exp_one_lt_three
  linarith

lemma log_four_mul_le (X : ℕ) (hX : 3 ≤ X) :
    Real.log (4 * X) ≤ 2 * Real.log (2 * X) := by
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have h1 : (4 : ℝ) * X ≤ (2 * X) ^ 2 := by nlinarith
  have h2 : Real.log (4 * X) ≤ Real.log ((2 * (X : ℝ)) ^ 2) :=
    Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  exact_mod_cast h2

lemma sqrt_two_mul_le (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg x), ?_⟩
  rw [mul_pow, Real.sq_sqrt hx]
  linarith

lemma sqrt_four_mul_le (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (4 * x) ≤ 2 * Real.sqrt x := by
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg x), ?_⟩
  rw [mul_pow, Real.sq_sqrt hx]
  linarith

/-- Replace `s ≤ a s'` and `l ≤ b l'` inside a bound `m ≤ K s l^k E`. -/
lemma transfer_bound (m s s' l l' E K a b : ℝ) (k : ℕ) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hl0 : 0 ≤ l) (hs0 : 0 ≤ s) (hs : s ≤ a * s') (hl : l ≤ b * l')
    (h : m ≤ K * s * l ^ k * E) :
    m ≤ K * a * b ^ k * (s' * l' ^ k * E) := by
  have h1 : l ^ k ≤ (b * l') ^ k := pow_le_pow_left₀ hl0 hl k
  have h2 : K * s ≤ K * (a * s') := mul_le_mul_of_nonneg_left hs hK
  have h3 : K * s * l ^ k ≤ K * (a * s') * (b * l') ^ k :=
    mul_le_mul h2 h1 (pow_nonneg hl0 k) ((mul_nonneg hK hs0).trans h2)
  calc m ≤ K * s * l ^ k * E := h
    _ ≤ K * (a * s') * (b * l') ^ k * E := mul_le_mul_of_nonneg_right h3 hE
    _ = K * a * b ^ k * (s' * l' ^ k * E) := by
        rw [mul_pow]
        ring

/-- The small case: `|A|⁴ ≤ N₀² E(A)` when `|A| ≤ N₀`; the factors `√X` and `log (2X)` are
at least `1`. -/
lemma card_small (X : ℕ) (hX : 3 ≤ X) (A : Finset ℕ) (N₀ : ℕ) (hA : A.card ≤ N₀) (B' : ℕ) :
    ((A.card : ℝ)) ^ 4 ≤
      (N₀ : ℝ) ^ 2 * (Real.sqrt X * Real.log (2 * X) ^ B' * (Finset.addEnergy A A : ℝ)) := by
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hlB : 1 ≤ Real.log (2 * X) ^ B' := one_le_pow₀ (one_le_log_two_mul X hX)
  have hE0 : (0 : ℝ) ≤ (Finset.addEnergy A A : ℝ) := Nat.cast_nonneg _
  have hE : ((A.card : ℝ)) ^ 2 ≤ (Finset.addEnergy A A : ℝ) := by
    exact_mod_cast (Finset.le_addEnergy_self (s := A))
  have hc : ((A.card : ℝ)) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hA) 2
  have h1 : (1 : ℝ) * 1 ≤ Real.sqrt X * Real.log (2 * X) ^ B' :=
    mul_le_mul hs hlB zero_le_one (le_trans zero_le_one hs)
  have h2 : (Finset.addEnergy A A : ℝ) ≤
      Real.sqrt X * Real.log (2 * X) ^ B' * (Finset.addEnergy A A : ℝ) := by
    calc (Finset.addEnergy A A : ℝ) = 1 * 1 * (Finset.addEnergy A A : ℝ) := by ring
      _ ≤ Real.sqrt X * Real.log (2 * X) ^ B' * (Finset.addEnergy A A : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hE0
  calc ((A.card : ℝ)) ^ 4 = (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 := by ring
    _ ≤ (N₀ : ℝ) ^ 2 * (Finset.addEnergy A A : ℝ) :=
        mul_le_mul hc hE (sq_nonneg _) (sq_nonneg _)
    _ ≤ (N₀ : ℝ) ^ 2 * (Real.sqrt X * Real.log (2 * X) ^ B' * (Finset.addEnergy A A : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- Final bookkeeping: a bound with constant `K` whenever `|A| > N₀` gives the bound with
constant `K + N₀²` always. -/
lemma finish_bound (X : ℕ) (hX : 3 ≤ X) (A : Finset ℕ) (N₀ : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (B' : ℕ)
    (h : ¬ A.card ≤ N₀ → ((A.card : ℝ)) ^ 4 ≤
      K * (Real.sqrt X * Real.log (2 * X) ^ B' * (Finset.addEnergy A A : ℝ))) :
    ((A.card : ℝ)) ^ 4 ≤
      (K + (N₀ : ℝ) ^ 2) * Real.sqrt X * Real.log (2 * X) ^ B' *
        (Finset.addEnergy A A : ℝ) := by
  have hl1 : 1 ≤ Real.log (2 * X) := one_le_log_two_mul X hX
  have hT0 : (0 : ℝ) ≤ Real.sqrt X * Real.log (2 * X) ^ B' * (Finset.addEnergy A A : ℝ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (le_trans zero_le_one hl1) _))
      (Nat.cast_nonneg _)
  have hrw : (K + (N₀ : ℝ) ^ 2) * Real.sqrt X * Real.log (2 * X) ^ B' *
        (Finset.addEnergy A A : ℝ) =
      K * (Real.sqrt X * Real.log (2 * X) ^ B' * (Finset.addEnergy A A : ℝ)) +
        (N₀ : ℝ) ^ 2 *
          (Real.sqrt X * Real.log (2 * X) ^ B' * (Finset.addEnergy A A : ℝ)) := by
    ring
  rw [hrw]
  have hK0 : (0 : ℝ) ≤
      K * (Real.sqrt X * Real.log (2 * X) ^ B' * (Finset.addEnergy A A : ℝ)) :=
    mul_nonneg hK hT0
  have hN0 : (0 : ℝ) ≤
      (N₀ : ℝ) ^ 2 * (Real.sqrt X * Real.log (2 * X) ^ B' * (Finset.addEnergy A A : ℝ)) :=
    mul_nonneg (sq_nonneg _) hT0
  by_cases hc : A.card ≤ N₀
  · have h1 := card_small X hX A N₀ hc B'
    linarith
  · have h1 := h hc
    linarith

end Energy

/-! ## Deliverable (1): the generic energy inequalities -/

/-- The energy inequality for sums with the hypothesis only at the `4N + 1` points
`k / (4N + 1)`, `0 ≤ k ≤ 4N` (all of which lie in `[0, 1)`). -/
theorem energy_sum_core_points (f g : ℕ → ℂ) (N : ℕ) (B : ℝ)
    (hB : ∀ k ∈ range (4 * N + 1),
      ‖expSum f N ((k : ℝ) / (4 * N + 1 : ℕ)) - expSum g N ((k : ℝ) / (4 * N + 1 : ℕ))‖ ≤ B)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 (2 * N)) :
    (∑ n ∈ A, ‖addCount f f N n - addCount g g N n‖) ^ 4 ≤
      B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m - g m‖ ^ 2) * (∑ m ∈ Icc 1 N, ‖f m + g m‖ ^ 2) ^ 2 *
        (Finset.addEnergy A A : ℝ) := by
  refine Energy.sum_energy_core f g N (4 * N + 1) B (by omega) hB A ?_
  intro a ha
  have h := mem_Icc.mp (hA ha)
  omega

/-- The energy inequality for sums: for `A ⊆ [1, 2N]`,
`(∑_{n ∈ A} ‖addCount f f N n - addCount g g N n‖)⁴ ≤ B² ‖f - g‖₂² (‖f + g‖₂²)² E(A)`. -/
theorem energy_sum_core (f g : ℕ → ℂ) (N : ℕ) (B : ℝ)
    (hB : ∀ α : ℝ, ‖expSum f N α - expSum g N α‖ ≤ B)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 (2 * N)) :
    (∑ n ∈ A, ‖addCount f f N n - addCount g g N n‖) ^ 4 ≤
      B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m - g m‖ ^ 2) * (∑ m ∈ Icc 1 N, ‖f m + g m‖ ^ 2) ^ 2 *
        (Finset.addEnergy A A : ℝ) :=
  energy_sum_core_points f g N B (fun _ _ => hB _) A hA

/-- The energy inequality for differences with the hypothesis only at the `2N + 1` points
`k / (2N + 1)`, `0 ≤ k ≤ 2N` (all of which lie in `[0, 1)`). -/
theorem energy_diff_core_points (f g : ℕ → ℂ) (N : ℕ) (B : ℝ)
    (hB : ∀ k ∈ range (2 * N + 1),
      ‖expSum f N ((k : ℝ) / (2 * N + 1 : ℕ)) - expSum g N ((k : ℝ) / (2 * N + 1 : ℕ))‖ ≤ B)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    (∑ h ∈ A, ‖subCount f f N h - subCount g g N h‖) ^ 4 ≤
      B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m - g m‖ ^ 2) *
        (2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) ^ 2 *
        (Finset.addEnergy A A : ℝ) :=
  Energy.diff_energy_core f g N (2 * N + 1) B (by omega) hB A hA

/-- The energy inequality for differences: for `A ⊆ [1, N]`,
`(∑_{h ∈ A} ‖subCount f f N h - subCount g g N h‖)⁴ ≤
  B² ‖f - g‖₂² (2 (‖f‖₂² + ‖g‖₂²))² E(A)`. -/
theorem energy_diff_core (f g : ℕ → ℂ) (N : ℕ) (B : ℝ)
    (hB : ∀ α : ℝ, ‖expSum f N α - expSum g N α‖ ≤ B)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    (∑ h ∈ A, ‖subCount f f N h - subCount g g N h‖) ^ 4 ≤
      B ^ 2 * (∑ m ∈ Icc 1 N, ‖f m - g m‖ ^ 2) *
        (2 * (∑ m ∈ Icc 1 N, ‖f m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2)) ^ 2 *
        (Finset.addEnergy A A : ℝ) :=
  energy_diff_core_points f g N B (fun _ _ => hB _) A hA

/-! ## Deliverable (2): the energy bounds for exceptional sets -/

/-- `SumPackage` implies `SumEnergyBound`.  With `(C, B, N₀)` from the package the constants
are `524288 C⁵ + N₀²` and the exponent `2B + 3`. -/
theorem sumEnergyBound_of (hP : SumPackage) : SumEnergyBound := by
  obtain ⟨C, B, N₀, hC, hpack⟩ := hP
  refine ⟨524288 * C ^ 5 + (N₀ : ℝ) ^ 2, 2 * B + 3, by positivity, ?_⟩
  intro X A hX hA
  refine Energy.finish_bound X hX A N₀ (524288 * C ^ 5) (by positivity) (2 * B + 3) ?_
  intro hcard
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hmem : ∀ n ∈ A, (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
    classical
    intro n hn
    have h := hA hn
    unfold sumFailures at h
    rw [mem_filter, mem_Icc] at h
    exact h
  have hbig : N₀ ≤ 2 * X := by
    by_contra hsmall
    apply hcard
    have h1 : A.card ≤ (Icc X (2 * X)).card :=
      card_le_card fun n hn => mem_Icc.mpr (hmem n hn).1
    rw [Nat.card_Icc] at h1
    omega
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hpack (2 * X) hbig
  have hA' : A ⊆ Icc 1 (2 * (2 * X)) := by
    intro n hn
    have h := (hmem n hn).1
    rw [mem_Icc]
    omega
  have hcore := energy_sum_core vM g (2 * X) _ hg1 A hA'
  have hgap : ∀ n ∈ A, ((2 * X : ℕ) : ℝ) / 8 ≤
      ‖addCount vM vM (2 * X) n - addCount g g (2 * X) n‖ := by
    intro n hn
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmem n hn
    exact hg4 n (by omega) h2 h3 h4
  have hLD : ∑ m ∈ Icc 1 (2 * X), ‖vM m - g m‖ ^ 2 ≤
      4 * (C * ((2 * X : ℕ) : ℝ) * Real.log ((2 * X : ℕ) : ℝ)) := by
    have h := Energy.sum_norm_sub_sq_le vM g (2 * X)
    linarith
  have hLS : ∑ m ∈ Icc 1 (2 * X), ‖vM m + g m‖ ^ 2 ≤
      4 * (C * ((2 * X : ℕ) : ℝ) * Real.log ((2 * X : ℕ) : ℝ)) := by
    have h := Energy.sum_norm_add_sq_le vM g (2 * X)
    linarith
  have hLS0 : (0 : ℝ) ≤ ∑ m ∈ Icc 1 (2 * X), ‖vM m + g m‖ ^ 2 :=
    sum_nonneg fun m _ => sq_nonneg _
  have key := Energy.card_le_of_gap (2 * X) (by omega) C B A
    (fun n => addCount vM vM (2 * X) n - addCount g g (2 * X) n) _ _ hgap hLD hLS0 hLS hcore
  have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by norm_num
  rw [hcast] at key
  have hl0 : (0 : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
    le_trans zero_le_one (Energy.one_le_log_two_mul X hX)
  have h := Energy.transfer_bound ((A.card : ℝ) ^ 4) (Real.sqrt (2 * (X : ℝ))) (Real.sqrt X)
    (Real.log (2 * (X : ℝ))) (Real.log (2 * (X : ℝ))) (Finset.addEnergy A A : ℝ)
    (262144 * C ^ 5) 2 1 (2 * B + 3) (by positivity) (Nat.cast_nonneg _) hl0
    (Real.sqrt_nonneg _) (Energy.sqrt_two_mul_le _ (by linarith)) (one_mul _).ge key
  calc ((A.card : ℝ)) ^ 4
      ≤ 262144 * C ^ 5 * 2 * 1 ^ (2 * B + 3) *
          (Real.sqrt X * Real.log (2 * X) ^ (2 * B + 3) * (Finset.addEnergy A A : ℝ)) := h
    _ = 524288 * C ^ 5 *
          (Real.sqrt X * Real.log (2 * X) ^ (2 * B + 3) * (Finset.addEnergy A A : ℝ)) := by
        rw [one_pow]
        ring

/-- `DiffPackage` implies `DiffEnergyBound`.  With `(C, B, N₀)` from the package the constants
are `524288 · 2^{2B+3} C⁵ + N₀²` and the exponent `2B + 3`. -/
theorem diffEnergyBound_of (hP : DiffPackage) : DiffEnergyBound := by
  obtain ⟨C, B, N₀, hC, hpack⟩ := hP
  refine ⟨524288 * 2 ^ (2 * B + 3) * C ^ 5 + (N₀ : ℝ) ^ 2, 2 * B + 3, by positivity, ?_⟩
  intro X A hX hA
  refine Energy.finish_bound X hX A N₀ (524288 * 2 ^ (2 * B + 3) * C ^ 5) (by positivity)
    (2 * B + 3) ?_
  intro hcard
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hmem : ∀ n ∈ A, (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q := by
    classical
    intro n hn
    have h := hA hn
    unfold diffFailuresAt at h
    rw [mem_filter, mem_Icc] at h
    exact h
  have hbig : N₀ ≤ 4 * X := by
    by_contra hsmall
    apply hcard
    have h1 : A.card ≤ (Icc X (2 * X)).card :=
      card_le_card fun n hn => mem_Icc.mpr (hmem n hn).1
    rw [Nat.card_Icc] at h1
    omega
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hpack (4 * X) hbig
  have hA' : A ⊆ Icc 1 (4 * X) := by
    intro n hn
    have h := (hmem n hn).1
    rw [mem_Icc]
    omega
  have hcore := energy_diff_core vM g (4 * X) _ hg1 A hA'
  have hgap : ∀ n ∈ A, ((4 * X : ℕ) : ℝ) / 8 ≤
      ‖subCount vM vM (4 * X) n - subCount g g (4 * X) n‖ := by
    intro n hn
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmem n hn
    exact hg4 n (by omega) (by omega) h3 h4
  have hLD : ∑ m ∈ Icc 1 (4 * X), ‖vM m - g m‖ ^ 2 ≤
      4 * (C * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ)) := by
    have h := Energy.sum_norm_sub_sq_le vM g (4 * X)
    linarith
  have hLS : 2 * (∑ m ∈ Icc 1 (4 * X), ‖vM m‖ ^ 2 + ∑ m ∈ Icc 1 (4 * X), ‖g m‖ ^ 2) ≤
      4 * (C * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ)) := by
    linarith
  have hLS0 : (0 : ℝ) ≤
      2 * (∑ m ∈ Icc 1 (4 * X), ‖vM m‖ ^ 2 + ∑ m ∈ Icc 1 (4 * X), ‖g m‖ ^ 2) :=
    mul_nonneg zero_le_two (add_nonneg (sum_nonneg fun m _ => sq_nonneg _)
      (sum_nonneg fun m _ => sq_nonneg _))
  have key := Energy.card_le_of_gap (4 * X) (by omega) C B A
    (fun n => subCount vM vM (4 * X) n - subCount g g (4 * X) n) _ _ hgap hLD hLS0 hLS hcore
  have hcast : ((4 * X : ℕ) : ℝ) = 4 * (X : ℝ) := by norm_num
  rw [hcast] at key
  have hl0 : (0 : ℝ) ≤ Real.log (4 * (X : ℝ)) := Real.log_nonneg (by linarith)
  have h := Energy.transfer_bound ((A.card : ℝ) ^ 4) (Real.sqrt (4 * (X : ℝ))) (Real.sqrt X)
    (Real.log (4 * (X : ℝ))) (Real.log (2 * (X : ℝ))) (Finset.addEnergy A A : ℝ)
    (262144 * C ^ 5) 2 2 (2 * B + 3) (by positivity) (Nat.cast_nonneg _) hl0
    (Real.sqrt_nonneg _) (Energy.sqrt_four_mul_le _ (by linarith))
    (Energy.log_four_mul_le X hX) key
  calc ((A.card : ℝ)) ^ 4
      ≤ 262144 * C ^ 5 * 2 * 2 ^ (2 * B + 3) *
          (Real.sqrt X * Real.log (2 * X) ^ (2 * B + 3) * (Finset.addEnergy A A : ℝ)) := h
    _ = 524288 * 2 ^ (2 * B + 3) * C ^ 5 *
          (Real.sqrt X * Real.log (2 * X) ^ (2 * B + 3) * (Finset.addEnergy A A : ℝ)) := by
        ring

end Goldbach
