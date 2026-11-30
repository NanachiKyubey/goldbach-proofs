import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.RoughFifthSquareError

/-!
Large-range companion of the rough-fifth parity cuts.

The bad set (three prime factors counted with multiplicity and not squarefree) is contained in
the set of central rough candidates whose complement is not squarefree, whose cardinality is
`≤ N / z` for every `z` with `z^5 ≤ N` by `Conjectures.Goldbach.RoughFifthSquareError`
(`z = ⌊N^(1/5)⌋` gives `N^(4/5)`).  The denominator is `≥ c N / (log N)^2` by
`Conjectures.Goldbach.RoughFifthMass`.  Since `(log N)^2 = o(N^(1/5))`, the ratio is eventually
below `1/100`.
-/

namespace Conjectures.Cuts.Taskaa69063e6489c23d04fa3fe5_aux

/-- The central rough candidates of `Conjectures.Goldbach.RoughFifthMass`. -/
def Cset (N : ℕ) : Finset ℕ :=
  {x6 ∈ Finset.range N | Nat.Prime x6 ∧ N < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * N ∧
    (1 : ℕ) < N - x6 ∧ N < (N - x6).minFac ^ (5 : ℕ)}

/-- The candidates counted by the numerator of the cut. -/
def Bset (N : ℕ) : Finset ℕ :=
  {x6 ∈ Cset N | ArithmeticFunction.cardFactors (N - x6) = (3 : ℕ) ∧ ¬ Squarefree (N - x6)}

theorem eventually_key (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → 100 * (Real.log (N:ℝ))^2 ≤ c * ((N:ℝ)^((1:ℝ)/5) - 1) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/5)).bound
    (c := c/200) (by positivity)
  have h' : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N:ℝ) ^ (2:ℝ)‖ ≤ (c/200) * ‖(N:ℝ) ^ ((1:ℝ)/5)‖ :=
    tendsto_natCast_atTop_atTop.eventually h
  have h2 : ∀ᶠ N : ℕ in Filter.atTop,
      100 * (Real.log (N:ℝ))^2 ≤ (c/2) * (N:ℝ)^((1:ℝ)/5) := by
    filter_upwards [h', Filter.eventually_ge_atTop (1:ℕ)] with N hN hN1
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have hrw : Real.log (N:ℝ) ^ (2:ℝ) = (Real.log (N:ℝ))^2 := Real.rpow_two _
    rw [Real.norm_of_nonneg (by rw [hrw]; positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg hN0 _), hrw] at hN
    linarith
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, (2:ℝ) ≤ (N:ℝ)^((1:ℝ)/5) := by
    have hx := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    simpa only [Function.comp_def] using hx
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (h2.and h3)
  refine ⟨M, fun N hN => ?_⟩
  obtain ⟨hA, hB⟩ := hM N hN
  nlinarith

theorem sq_err (N z : ℕ) (hz : 1 ≤ z) (hzN : z^5 ≤ N) :
    z * {p ∈ Cset N | ¬ Squarefree (N - p)}.card ≤ N := by
  have h := Conjectures.Goldbach.RoughFifthSquareError
  dsimp only at h
  exact h N z hz hzN

theorem bset_subset (N : ℕ) : Bset N ⊆ {p ∈ Cset N | ¬ Squarefree (N - p)} := by
  intro p hp
  simp only [Bset, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.2⟩

theorem bset_card_le (N z : ℕ) (hz : 1 ≤ z) (hzN : z^5 ≤ N) : z * (Bset N).card ≤ N :=
  le_trans (Nat.mul_le_mul_left z (Finset.card_le_card (bset_subset N))) (sq_err N z hz hzN)

end Conjectures.Cuts.Taskaa69063e6489c23d04fa3fe5_aux

open Conjectures.Cuts.Taskaa69063e6489c23d04fa3fe5_aux

theorem Conjectures.Cuts.Taskaa69063e6489c23d04fa3fe5 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000000 : ℕ) < x2 → Even x2 → ↑{x6 ∈ {x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (x2 - x6) = (3 : ℕ) ∧ ¬Squarefree (x2 - x6)}.card ≤ (1 / 100 : ℝ) * ↑{x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)}.card := by
  have hmass' := Conjectures.Goldbach.RoughFifthMass
  dsimp only at hmass'
  obtain ⟨c, hc, N₀, hmass⟩ := hmass'
  obtain ⟨M, hM⟩ := eventually_key c hc
  refine ⟨max (max M N₀) 1000001, fun N hN _ hEven => ?_⟩
  have hMN : M ≤ N := le_trans (le_max_left M N₀) (le_of_max_le_left hN)
  have hN₀N : N₀ ≤ N := le_trans (le_max_right M N₀) (le_of_max_le_left hN)
  have hbig : 1000001 ≤ N := le_of_max_le_right hN
  have hN1 : 1 ≤ N := by omega
  have hlog : 100 * (Real.log (N:ℝ))^2 ≤ c * ((N:ℝ)^((1:ℝ)/5) - 1) := hM N hMN
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  set z : ℕ := ⌊(N:ℝ)^((1:ℝ)/5)⌋₊
  have hz1 : 1 ≤ z := by
    apply Nat.le_floor
    exact Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hz5 : z^5 ≤ N := by
    have hle : (z:ℝ) ≤ (N:ℝ)^((1:ℝ)/5) := Nat.floor_le (Real.rpow_nonneg hN0 _)
    have hpow : (z:ℝ)^5 ≤ ((N:ℝ)^((1:ℝ)/5))^5 := pow_le_pow_left₀ (by positivity) hle 5
    have hrw : ((N:ℝ)^((1:ℝ)/5))^5 = (N:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
      norm_num
    have hfin : (z:ℝ)^5 ≤ (N:ℝ) := by linarith
    exact_mod_cast hfin
  have hzgt : (N:ℝ)^((1:ℝ)/5) - 1 < (z:ℝ) := by
    have h1 : (N:ℝ)^((1:ℝ)/5) < (z:ℝ) + 1 := by
      have h2 := Nat.lt_floor_add_one ((N:ℝ)^((1:ℝ)/5))
      have h3 : (N:ℝ)^((1:ℝ)/5) < ((⌊(N:ℝ)^((1:ℝ)/5)⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast h2
      simpa only [z] using h3
    linarith
  have hnum : (z:ℝ) * ((Bset N).card : ℝ) ≤ (N:ℝ) := by
    exact_mod_cast bset_card_le N z hz1 hz5
  have hden : c * (N:ℝ) ≤ ((Cset N).card : ℝ) * (Real.log (N:ℝ))^2 := hmass N hN₀N hEven
  have hC : 100 * (Real.log (N:ℝ))^2 ≤ c * (z:ℝ) :=
    le_trans hlog (mul_le_mul_of_nonneg_left (le_of_lt hzgt) hc.le)
  have hA : c * (z:ℝ) * ((Bset N).card : ℝ) ≤ c * (N:ℝ) := by
    have hx := mul_le_mul_of_nonneg_left hnum hc.le
    linarith
  have hB : 100 * (Real.log (N:ℝ))^2 * ((Bset N).card : ℝ) ≤ c * (z:ℝ) * ((Bset N).card : ℝ) :=
    mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
  have hD : 100 * (Real.log (N:ℝ))^2 * ((Bset N).card : ℝ) ≤
      ((Cset N).card : ℝ) * (Real.log (N:ℝ))^2 := le_trans hB (le_trans hA hden)
  have hL : 0 < (Real.log (N:ℝ))^2 := by
    have hpos : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    positivity
  have hE : 100 * ((Bset N).card : ℝ) ≤ ((Cset N).card : ℝ) := by
    have hD' : (100 * ((Bset N).card : ℝ)) * (Real.log (N:ℝ))^2 ≤
        ((Cset N).card : ℝ) * (Real.log (N:ℝ))^2 := by linarith
    exact le_of_mul_le_mul_right hD' hL
  change ((Bset N).card : ℝ) ≤ (1 / 100 : ℝ) * ((Cset N).card : ℝ)
  linarith
