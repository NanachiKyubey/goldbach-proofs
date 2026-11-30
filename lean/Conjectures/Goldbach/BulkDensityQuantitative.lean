import Mathlib
import Conjectures.Goldbach.BulkDensityOne

/-!
# A quantitative form of the bulk density-one theorem

The verified theorem `Conjectures.Goldbach.BulkDensityOne` states that the number of even
targets in the inner window `[13x/12, 5x/4]` without a central prime pair is `o(x)`.
Its proof actually bounds that number by `C x / (log x)^21` with
`C = 3000000 · 4^39 · boundC`, where `boundC = 2 · 18432^2 · (2^32)^2`.  The first theorem
records this quantitative bound and the second translates it into a statement about
representations by two primes of the central third: for all but `C x / (log x)^21` even
`n ∈ [13x/12, 5x/4]`, `n` is a sum of two primes both lying in `[n/3, 2n/3]`.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace BulkQuantitative

open Finset Classical

/-- Quantitative bulk density one: the number of holes is at most
`3000000 · 4^39 · boundC · x / (log x)^21`. -/
theorem bulk_density_quantitative :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ((BulkCircle.holes x).card : ℝ) ≤
        (3000000 * 4 ^ 39 * BulkCircle.boundC) * (x : ℝ) / (Real.log (x : ℝ)) ^ 21 := by
  obtain ⟨X₁, hfb⟩ := Filter.eventually_atTop.mp BulkCircle.fixed_block
  obtain ⟨X₂, hg⟩ := Filter.eventually_atTop.mp BulkCircle.eventually_grid
  refine ⟨max (max X₁ X₂) 100, ?_⟩
  intro x hx
  have hx100 : 100 ≤ x := (Nat.le_max_right _ _).trans hx
  have hfb' : ∀ M : ℕ, (((Finset.Ico (M - BulkCircle.block x) M) ∩ BulkCircle.holes x).card : ℝ) ≤
      BulkCircle.boundC * x / (Real.log x) ^ 60 := hfb x (by omega)
  have hg' : 1000000000 * (BulkCircle.root x) ^ 4 ≤ x := hg x (by omega)
  obtain ⟨hH, hHx, _, hnum, _, _, _⟩ := BulkCircle.grid_bounds x hg'
  have hI : (Finset.Ico x (2 * x)).filter (fun n => n ∈ BulkCircle.holes x) = BulkCircle.holes x := by
    ext n
    constructor
    · intro hn
      exact (Finset.mem_filter.mp hn).2
    · intro hn
      have hgt := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hn⟩
  have short (M : ℕ) :
      (Finset.Ico (M - BulkCircle.block x) M).filter (fun n => n ∈ BulkCircle.holes x) =
        (Finset.Ico (M - BulkCircle.block x) M) ∩ BulkCircle.holes x := by
    ext n
    simp
  have bound := GoldbachEstermann.dyadic_short_block_count (fun n => n ∈ BulkCircle.holes x)
    hH hHx (BulkCircle.boundC * x / (Real.log x) ^ 60) (fun M _ _ => by rw [short]; exact hfb' M)
  rw [hI] at bound
  have hlog : Real.log (x : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < x)))
  have hc := GoldbachMajorArc.Polylog.cutoff_le_log 39 (by omega : 2 ≤ x)
  have hfactor : ((x / BulkCircle.block x + 1 : ℕ) : ℝ) ≤
      (3000000 * 4 ^ 39) * (Real.log x) ^ 39 := by
    have hnum' : ((x / BulkCircle.block x + 1 : ℕ) : ℝ) ≤ 3000000 * (BulkCircle.root x : ℝ) := by
      exact_mod_cast hnum
    rw [mul_pow] at hc
    dsimp [BulkCircle.root] at hnum'
    linarith only [hc, hnum']
  calc ((BulkCircle.holes x).card : ℝ)
      ≤ ((x / BulkCircle.block x + 1 : ℕ) : ℝ) *
          (BulkCircle.boundC * x / (Real.log x) ^ 60) := bound
    _ ≤ ((3000000 * 4 ^ 39) * (Real.log x) ^ 39) *
          (BulkCircle.boundC * x / (Real.log x) ^ 60) :=
        mul_le_mul_of_nonneg_right hfactor (by unfold BulkCircle.boundC; positivity)
    _ = (3000000 * 4 ^ 39 * BulkCircle.boundC) * (x : ℝ) / (Real.log x) ^ 21 := by field_simp

/-- Quantitative central Goldbach: there are `C > 0` and `X₀` such that for every
`x ≥ X₀` all but `C x / (log x)^21` even `n ∈ [13x/12, 5x/4]` are sums of two primes
both lying in `[n/3, 2n/3]`. -/
theorem central_goldbach_quantitative :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      (((Finset.range (2 * x + 1)).filter (fun n => Even n ∧ 13 * x ≤ 12 * n ∧ 4 * n ≤ 5 * x ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) ≤
        C * (x : ℝ) / (Real.log (x : ℝ)) ^ 21 := by
  obtain ⟨X₀, hQ⟩ := bulk_density_quantitative
  refine ⟨3000000 * 4 ^ 39 * BulkCircle.boundC, by unfold BulkCircle.boundC; positivity, X₀, ?_⟩
  intro x hx
  have hsub : (Finset.range (2 * x + 1)).filter (fun n => Even n ∧ 13 * x ≤ 12 * n ∧ 4 * n ≤ 5 * x ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n) ⊆ BulkCircle.holes x := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases hn with ⟨hnr, heven, h13, h45, hno⟩
    have hnt : n ∈ BulkCircle.target x := by
      rw [BulkCircle.target, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, heven, h13, h45⟩
    rw [BulkCircle.holes, Finset.mem_filter]
    refine ⟨hnt, ?_⟩
    by_contra hne
    have hnonneg : ∀ p ∈ (BulkCircle.band x).filter (fun p => n - p ∈ BulkCircle.band x ∧ p ≤ n),
        0 ≤ GoldbachMajorArc.primeWeight p * GoldbachMajorArc.primeWeight (n - p) := by
      intro p _
      dsimp [GoldbachMajorArc.primeWeight]
      split_ifs <;> positivity
    have hpos : 0 < BulkCircle.rep x n :=
      lt_of_le_of_ne (Finset.sum_nonneg hnonneg) (Ne.symm hne)
    obtain ⟨p, hp, hterm⟩ := (Finset.sum_pos_iff_of_nonneg hnonneg).mp hpos
    have hp' := Finset.mem_filter.mp hp
    have hband := Finset.mem_filter.mp hp'.1
    have hband2 := Finset.mem_filter.mp hp'.2.1
    have hprime : p.Prime := by
      by_contra hnp
      have hz : GoldbachMajorArc.primeWeight p = 0 := by
        simp [GoldbachMajorArc.primeWeight, hnp]
      rw [hz, zero_mul] at hterm
      exact lt_irrefl 0 hterm
    have hqprime : (n - p).Prime := by
      by_contra hnq
      have hz : GoldbachMajorArc.primeWeight (n - p) = 0 := by
        simp [GoldbachMajorArc.primeWeight, hnq]
      rw [hz, mul_zero] at hterm
      exact lt_irrefl 0 hterm
    apply hno
    refine ⟨p, n - p, hprime, hqprime, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · omega
  have hcard := Finset.card_le_card hsub
  have hcardR : (((Finset.range (2 * x + 1)).filter (fun n => Even n ∧ 13 * x ≤ 12 * n ∧
      4 * n ≤ 5 * x ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
        n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) ≤
      ((BulkCircle.holes x).card : ℝ) := by exact_mod_cast hcard
  have hQ' := hQ x hx
  linarith

end BulkQuantitative
end Conjectures.Goldbach
