import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-!
# Unconditional gaps between Goldbach numbers

The verified theorem `Conjectures.Goldbach.EstermannAlmostAllPolylog` bounds the number of
even numbers up to `Y` that are not sums of two primes by `Y / (log Y)^A` for every `A > 0`.
If an interval of length `L` contained no Goldbach number, all of its even numbers would be
exceptional, so `L / 2` is bounded by the exceptional count.  This gives the pointwise
statement: for every `A > 0` and all large `X`, every interval of length
`2 ⌈X / (log X)^A⌉ + 2` inside `[X, 3X]` contains a sum of two primes.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace GoldbachGaps

open Finset

/-- The number of prime pairs representing `m`. -/
noncomputable def reps (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

lemma reps_eq_zero_iff (m : ℕ) : reps m = 0 ↔ ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = m := by
  constructor
  · intro h ⟨q, r, hq, hr, hsum⟩
    have hmem : q ∈ (Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p)) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (by omega), hq, ?_⟩
      have : m - q = r := by omega
      rw [this]
      exact hr
    have hpos : 0 < ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card :=
      Finset.card_pos.mpr ⟨q, hmem⟩
    unfold reps at h
    omega
  · intro h
    unfold reps
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpm : p ≤ m := by have := Finset.mem_range.mp hp.1; omega
    exact h ⟨p, m - p, hp.2.1, hp.2.2, by omega⟩

/-- For every `A > 0` there is `X₀` such that for every `X ≥ X₀` and every `a ∈ [X, 3X]` with
`a + 2 ⌈X / (log X)^A⌉ + 2 ≤ 3X`, the interval `[a, a + 2 ⌈X / (log X)^A⌉ + 2]` contains a sum
of two primes. -/
theorem goldbach_gaps_polylog :
    ∀ A : ℝ, 0 < A → ∃ X₀ : ℕ, ∀ X a : ℕ, X₀ ≤ X → X ≤ a →
      a + (2 * ⌈(X : ℝ) / (Real.log (X : ℝ)) ^ A⌉₊ + 2) ≤ 3 * X →
      ∃ m : ℕ, a ≤ m ∧ m ≤ a + (2 * ⌈(X : ℝ) / (Real.log (X : ℝ)) ^ A⌉₊ + 2) ∧ Even m ∧
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m := by
  intro A hA
  have hA' : 0 < A + 1 := by positivity
  obtain ⟨hEA, _⟩ := EstermannAlmostAllPolylog
  obtain ⟨X₀, hE⟩ := hEA (A + 1) hA'
  refine ⟨max X₀ 64, ?_⟩
  intro X a hX ha hab
  have hX0 : X₀ ≤ X := (Nat.le_max_left _ _).trans hX
  have hX64 : 64 ≤ X := (Nat.le_max_right _ _).trans hX
  set Y : ℕ := ⌈(X : ℝ) / (Real.log (X : ℝ)) ^ A⌉₊
  have hlogX : 3 < Real.log (X : ℝ) := by
    have h1 : Real.log 64 ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hX64)
    have h2 : Real.log 64 = 6 * Real.log 2 := by
      have : (64 : ℝ) = 2 ^ (6 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
  have hYge : (X : ℝ) / (Real.log (X : ℝ)) ^ A ≤ (Y : ℝ) := Nat.le_ceil _
  have hdenpos : 0 < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hlogXpos A
  by_contra hcon
  push Not at hcon
  set S := (Finset.Ico a (a + (2 * Y + 2) + 1)).filter Even
  have hinj : Set.InjOn (fun r : ℕ => 2 * ((a + 1) / 2) + 2 * r) (Finset.range (Y + 1)) := by
    intro r _ s _ hrs
    dsimp only at hrs
    omega
  have hsubS : (Finset.range (Y + 1)).image (fun r : ℕ => 2 * ((a + 1) / 2) + 2 * r) ⊆ S := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : 2 * ((a + 1) / 2) ≤ a + 1 := by omega
      omega
    · have : r ≤ Y := by have := Finset.mem_range.mp hr; omega
      omega
    · exact ⟨(a + 1) / 2 + r, by omega⟩
  have hScard : Y + 1 ≤ S.card := by
    have h1 : (Finset.range (Y + 1)).card ≤ S.card := by
      calc (Finset.range (Y + 1)).card
          = ((Finset.range (Y + 1)).image (fun r : ℕ => 2 * ((a + 1) / 2) + 2 * r)).card := by
            rw [Finset.card_image_of_injOn hinj]
        _ ≤ S.card := Finset.card_le_card hsubS
    simpa using h1
  set NG := (Finset.range (3 * X + 1)).filter (fun m => 4 ≤ m ∧ Even m ∧ reps m = 0)
  have hSsub : S ⊆ NG := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, hm.2, ?_⟩
    rw [reps_eq_zero_iff]
    intro ⟨p, q, hp, hq, hsum⟩
    exact hcon m hm.1.1 (by omega) hm.2 p q hp hq (by omega)
  have hNG : (NG.card : ℝ) ≤ (3 * X : ℝ) / (Real.log (3 * X : ℝ)) ^ (A + 1) := by
    have hNGdef : NG = (Finset.range (3 * X + 1)).filter (fun n => 4 ≤ n ∧ Even n ∧
        ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card = 0) := rfl
    have hcast : ((3 * X : ℕ) : ℝ) = 3 * (X : ℝ) := by push_cast; ring
    have h1 : (NG.card : ℝ) ≤ (3 * X : ℝ) * (Real.log (3 * X : ℝ)) ^ (-(A + 1)) := by
      rw [hNGdef]
      have h2 := hE (3 * X) (by omega)
      rw [hcast] at h2
      exact h2
    have hX64R : (64 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX64
    have hpos : (0 : ℝ) ≤ Real.log (3 * X : ℝ) := Real.log_nonneg (by linarith)
    have h2 : (Real.log (3 * X : ℝ)) ^ (-(A + 1)) = ((Real.log (3 * X : ℝ)) ^ (A + 1))⁻¹ :=
      Real.rpow_neg hpos (A + 1)
    rw [h2] at h1
    rw [div_eq_mul_inv]
    exact h1
  have hlog3 : Real.log (X : ℝ) ≤ Real.log (3 * X : ℝ) := by
    have : (X : ℝ) ≤ 3 * (X : ℝ) := by linarith
    exact Real.log_le_log (by positivity) this
  have hden : (Real.log (X : ℝ)) ^ (A + 1) ≤ (Real.log (3 * X : ℝ)) ^ (A + 1) :=
    Real.rpow_le_rpow (by linarith) hlog3 (by positivity)
  have hLpow : (Real.log (X : ℝ)) ^ (A + 1) =
      (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ) := by
    rw [Real.rpow_add hlogXpos, Real.rpow_one]
  have hkey : (3 * X : ℝ) / (Real.log (3 * X : ℝ)) ^ (A + 1) < (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hlog3pos : 0 < Real.log (3 * X : ℝ) := by linarith
    rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hlog3pos (A + 1)) hdenpos]
    have h1 : (3 * X : ℝ) * (Real.log (X : ℝ)) ^ A < (X : ℝ) * (Real.log (3 * X : ℝ)) ^ (A + 1) := by
      have h2 : (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ) ≤
          (Real.log (3 * X : ℝ)) ^ (A + 1) := by
        rw [← hLpow]
        exact hden
      have h3 : 3 * (Real.log (X : ℝ)) ^ A < (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ) := by
        nlinarith
      have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
      have h4 : (X : ℝ) * (3 * (Real.log (X : ℝ)) ^ A) <
          (X : ℝ) * ((Real.log (X : ℝ)) ^ A * Real.log (X : ℝ)) :=
        mul_lt_mul_of_pos_left h3 hXpos
      have h5 : (X : ℝ) * (3 * (Real.log (X : ℝ)) ^ A) =
          3 * (X : ℝ) * (Real.log (X : ℝ)) ^ A := by ring
      have h6 : (X : ℝ) * ((Real.log (X : ℝ)) ^ A * Real.log (X : ℝ)) ≤
          (X : ℝ) * (Real.log (3 * X : ℝ)) ^ (A + 1) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith [h4, h5, h6]
    linarith
  have hYreal : (X : ℝ) / (Real.log (X : ℝ)) ^ A ≤ (Y : ℝ) := hYge
  have hcontra : ((Y + 1 : ℕ) : ℝ) ≤ (NG.card : ℝ) := by exact_mod_cast hScard.trans (Finset.card_le_card hSsub)
  have hY1 : (X : ℝ) / (Real.log (X : ℝ)) ^ A ≤ ((Y + 1 : ℕ) : ℝ) := by
    have : ((Y + 1 : ℕ) : ℝ) = (Y : ℝ) + 1 := by push_cast; ring
    linarith
  linarith

/-- Under GRH, for every `ε > 0` there are `C > 0` and `X₀` such that for every `X ≥ X₀`
and every `a ∈ [X, 3X]` with `a + 2(⌈C (3X)^(1/2+ε)⌉ + 1) + 2 ≤ 3X`, the interval
`[a, a + 2(⌈C (3X)^(1/2+ε)⌉ + 1) + 2]` contains a sum of two primes. -/
theorem grh_goldbach_gaps
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X a : ℕ, X₀ ≤ X → X ≤ a →
      a + (2 * (⌈C * (3 * X : ℝ) ^ (1 / 2 + ε)⌉₊ + 1) + 2) ≤ 3 * X →
      ∃ m : ℕ, a ≤ m ∧ m ≤ a + (2 * (⌈C * (3 * X : ℝ) ^ (1 / 2 + ε)⌉₊ + 1) + 2) ∧ Even m ∧
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m := by
  obtain ⟨C, X₀, hC, hE⟩ := GrhGoldbachExceptionDensity hGRH ε hε
  refine ⟨C, hC, max X₀ 64, ?_⟩
  intro X a hX ha hab
  have hX0 : X₀ ≤ X := (Nat.le_max_left _ _).trans hX
  have hX64 : 64 ≤ X := (Nat.le_max_right _ _).trans hX
  set Y : ℕ := ⌈C * (3 * X : ℝ) ^ (1 / 2 + ε)⌉₊ + 1
  by_contra hcon
  push Not at hcon
  set S := (Finset.Ico a (a + (2 * Y + 2) + 1)).filter Even
  have hinj : Set.InjOn (fun r : ℕ => 2 * ((a + 1) / 2) + 2 * r) (Finset.range (Y + 1)) := by
    intro r _ s _ hrs
    dsimp only at hrs
    omega
  have hsubS : (Finset.range (Y + 1)).image (fun r : ℕ => 2 * ((a + 1) / 2) + 2 * r) ⊆ S := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : 2 * ((a + 1) / 2) ≤ a + 1 := by omega
      omega
    · have : r ≤ Y := by have := Finset.mem_range.mp hr; omega
      omega
    · exact ⟨(a + 1) / 2 + r, by omega⟩
  have hScard : Y + 1 ≤ S.card := by
    have h1 : (Finset.range (Y + 1)).card ≤ S.card := by
      calc (Finset.range (Y + 1)).card
          = ((Finset.range (Y + 1)).image (fun r : ℕ => 2 * ((a + 1) / 2) + 2 * r)).card := by
            rw [Finset.card_image_of_injOn hinj]
        _ ≤ S.card := Finset.card_le_card hsubS
    simpa using h1
  set NG := (Finset.range (3 * X + 1)).filter (fun m => 4 ≤ m ∧ Even m ∧ reps m = 0)
  have hSsub : S ⊆ NG := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, hm.2, ?_⟩
    rw [reps_eq_zero_iff]
    intro ⟨p, q, hp, hq, hsum⟩
    exact hcon m hm.1.1 (by omega) hm.2 p q hp hq (by omega)
  have hNG : (NG.card : ℝ) ≤ C * (3 * X : ℝ) ^ (1 / 2 + ε) := by
    have hNGdef : NG = (Finset.range (3 * X + 1)).filter (fun n => 4 ≤ n ∧ n % 2 = 0 ∧
        ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card = 0) := by
      ext m
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hm, h4, heven, hreps⟩
        exact ⟨hm, h4, Nat.even_iff.mp heven, hreps⟩
      · rintro ⟨hm, h4, hmod, hreps⟩
        exact ⟨hm, h4, Nat.even_iff.mpr hmod, hreps⟩
    have hcast : ((3 * X : ℕ) : ℝ) = 3 * (X : ℝ) := by push_cast; ring
    rw [hNGdef]
    have h2 := hE (3 * X) (by omega)
    rw [hcast] at h2
    exact h2
  have hcontra : ((Y + 1 : ℕ) : ℝ) ≤ (NG.card : ℝ) := by
    exact_mod_cast hScard.trans (Finset.card_le_card hSsub)
  have hYge : C * (3 * X : ℝ) ^ (1 / 2 + ε) < ((Y + 1 : ℕ) : ℝ) := by
    have h1 : C * (3 * X : ℝ) ^ (1 / 2 + ε) ≤ (⌈C * (3 * X : ℝ) ^ (1 / 2 + ε)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((Y + 1 : ℕ) : ℝ) = (⌈C * (3 * X : ℝ) ^ (1 / 2 + ε)⌉₊ : ℝ) + 2 := by
      dsimp [Y]
      push_cast
      ring
    linarith
  linarith

end GoldbachGaps
end Conjectures.Goldbach
