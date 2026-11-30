import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

/-!
# Almost every even number starts a long run of Goldbach numbers

The verified theorem `Conjectures.Goldbach.EstermannAlmostAllPolylog` bounds the number of
even numbers up to `Y` that are not sums of two primes by `Y / (log Y)^A` for every `A > 0`.
Applying it to the shifted targets `n + s` for all even `s ≤ 2 (log X)^(A/2)` and taking a
union bound shows: for every `A > 0` and all large `X`, all but `X / (log X)^A` even
`n ∈ [X, 2X)` have every even number in `[n, n + 2 (log X)^(A/2)]` a sum of two primes.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace GoldbachRuns

open Finset Classical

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

/-- For every `A > 0` there is `X₀` such that for every `X ≥ X₀` with
`2 ⌊(log X)^(A/2)⌋ + 1 ≤ X`, all but `X / (log X)^A` even `n ∈ [X, 2X)` have `n + s` a sum
of two primes for every even `s ≤ 2 ⌊(log X)^(A/2)⌋`. -/
theorem almost_all_goldbach_runs :
    ∀ A : ℝ, 0 < A → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      2 * ⌊(Real.log (X : ℝ)) ^ (A / 2)⌋₊ + 1 ≤ X →
      (((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ ∃ s : ℕ,
        s ≤ 2 * ⌊(Real.log (X : ℝ)) ^ (A / 2)⌋₊ ∧ Even s ∧
        ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n + s)).card : ℝ) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  intro A hA
  set A' : ℝ := 3 * A / 2 + 1
  have hA' : 0 < A' := by positivity
  obtain ⟨hEA, _⟩ := EstermannAlmostAllPolylog
  obtain ⟨X₀, hE⟩ := hEA A' hA'
  refine ⟨max X₀ 16384, ?_⟩
  intro X hX hYX
  have hX0 : X₀ ≤ X := (Nat.le_max_left _ _).trans hX
  have hX16 : 16384 ≤ X := (Nat.le_max_right _ _).trans hX
  have hE' := hE (3 * X) (by omega)
  have hlogX : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.log 16384 ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hX16)
    have h2 : Real.log 16384 = 14 * Real.log 2 := by
      have : (16384 : ℝ) = 2 ^ (14 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  set Y : ℕ := ⌊(Real.log (X : ℝ)) ^ (A / 2)⌋₊
  have hYpos : 0 < Y := Nat.floor_pos.mpr (Real.one_le_rpow hlogX (by positivity))
  set B := (Finset.Ico X (2 * X)).filter (fun n => Even n ∧ ∃ s : ℕ,
    s ≤ 2 * Y ∧ Even s ∧ ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n + s)
  set NG := (Finset.range (3 * X + 1)).filter (fun m => 4 ≤ m ∧ Even m ∧ reps m = 0)
  have hsub : B ⊆ (Finset.range (2 * Y + 1)).biUnion (fun s =>
      (Finset.Ico X (2 * X)).filter (fun n => Even n ∧ Even s ∧
        ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n + s)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases hn with ⟨hnI, heven, ⟨s, hs, hseven, hno⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hnI, heven, hseven, hno⟩
  have hterm : ∀ s ∈ Finset.range (2 * Y + 1),
      ((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ Even s ∧
        ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n + s)).card ≤ NG.card := by
    intro s hs
    have hs2 : s ≤ 2 * Y := by have := Finset.mem_range.mp hs; omega
    have hinj : Set.InjOn (fun n => n + s)
        ((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ Even s ∧
          ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n + s)) := by
      intro a _ b _ hab
      dsimp only at hab
      omega
    have himg : ((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ Even s ∧
        ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n + s)).image (fun n => n + s) ⊆ NG := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hnI, heven, hseven, hno⟩
      have hnI' := Finset.mem_Ico.mp hnI
      have heven' : Even (n + s) := by
        obtain ⟨a, ha⟩ := heven
        obtain ⟨b, hb⟩ := hseven
        exact ⟨a + b, by omega⟩
      refine ⟨Finset.mem_range.mpr (by omega), by omega, heven', ?_⟩
      rw [reps_eq_zero_iff]
      exact hno
    have h1 := Finset.card_image_of_injOn hinj
    have h2 := Finset.card_le_card himg
    omega
  have hcardB : B.card ≤ ∑ s ∈ Finset.range (2 * Y + 1),
      ((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ Even s ∧
        ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n + s)).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Finset.range (2 * Y + 1)) (t := fun s =>
      (Finset.Ico X (2 * X)).filter (fun n => Even n ∧ Even s ∧
        ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n + s))
    exact h1.trans h2
  have hNG : (NG.card : ℝ) ≤ (3 * X : ℝ) / (Real.log (3 * X : ℝ)) ^ A' := by
    have hNGdef : NG = (Finset.range (3 * X + 1)).filter (fun n => 4 ≤ n ∧ Even n ∧
        ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card = 0) := rfl
    have hcast : ((3 * X : ℕ) : ℝ) = 3 * (X : ℝ) := by push_cast; ring
    have h1 : (NG.card : ℝ) ≤ (3 * X : ℝ) * (Real.log (3 * X : ℝ)) ^ (-A') := by
      rw [hNGdef]
      have h2 := hE'
      rw [hcast] at h2
      exact h2
    have h2 : (Real.log (3 * X : ℝ)) ^ (-A') = ((Real.log (3 * X : ℝ)) ^ A')⁻¹ := by
      have hX16R : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ≤ X)
      have hpos : (0 : ℝ) ≤ Real.log (3 * X : ℝ) := Real.log_nonneg (by linarith)
      exact Real.rpow_neg hpos A'
    rw [h2] at h1
    rw [div_eq_mul_inv]
    exact h1
  have hsum : (B.card : ℝ) ≤ ((2 * Y + 1 : ℕ) : ℝ) * ((3 * X : ℝ) / (Real.log (3 * X : ℝ)) ^ A') := by
    have h1 : (B.card : ℝ) ≤ ∑ s ∈ Finset.range (2 * Y + 1),
        ((((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ Even s ∧
          ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n + s)).card : ℕ) : ℝ) := by
      exact_mod_cast hcardB
    have h2 : (∑ s ∈ Finset.range (2 * Y + 1),
        ((((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ Even s ∧
          ¬ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n + s)).card : ℕ) : ℝ)) ≤
        ∑ _s ∈ Finset.range (2 * Y + 1), (NG.card : ℝ) := by
      refine Finset.sum_le_sum fun s hs => ?_
      exact_mod_cast hterm s hs
    have h3 : (∑ _s ∈ Finset.range (2 * Y + 1), (NG.card : ℝ)) = ((2 * Y + 1 : ℕ) : ℝ) * (NG.card : ℝ) := by
      rw [Finset.sum_const, Finset.card_range]
      simp
    have h4 : ((2 * Y + 1 : ℕ) : ℝ) * (NG.card : ℝ) ≤
        ((2 * Y + 1 : ℕ) : ℝ) * ((3 * X : ℝ) / (Real.log (3 * X : ℝ)) ^ A') :=
      mul_le_mul_of_nonneg_left hNG (by positivity)
    linarith
  have hlog3 : Real.log (X : ℝ) ≤ Real.log (3 * X : ℝ) := by
    have : (X : ℝ) ≤ 3 * (X : ℝ) := by linarith
    exact Real.log_le_log (by positivity) this
  have hYle : ((Y : ℕ) : ℝ) ≤ (Real.log (X : ℝ)) ^ (A / 2) := Nat.floor_le (by positivity)
  have hden : (Real.log (X : ℝ)) ^ A' ≤ (Real.log (3 * X : ℝ)) ^ A' :=
    Real.rpow_le_rpow (by linarith) hlog3 (by positivity)
  have hY1 : ((2 * Y + 1 : ℕ) : ℝ) ≤ 3 * (Real.log (X : ℝ)) ^ (A / 2) := by
    have h1 : ((2 * Y + 1 : ℕ) : ℝ) = 2 * (Y : ℝ) + 1 := by push_cast; ring
    have h2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (A / 2) :=
      Real.one_le_rpow hlogX (by positivity)
    linarith
  have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
  have hYposR : 0 < (Real.log (X : ℝ)) ^ (A / 2) := Real.rpow_pos_of_pos hlogXpos _
  have hpowA : (Real.log (X : ℝ)) ^ (A / 2) * (Real.log (X : ℝ)) ^ A' =
      (Real.log (X : ℝ)) ^ (A / 2 + A') := by
    rw [← Real.rpow_add hlogXpos]
  have hexp : A / 2 + A' = 2 * A + 1 := by dsimp [A']; ring
  have hkey : ((2 * Y + 1 : ℕ) : ℝ) * ((3 * X : ℝ) / (Real.log (3 * X : ℝ)) ^ A') ≤
      (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hX16R2 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ≤ X)
    have hL3 : 0 ≤ Real.log (3 * X : ℝ) := Real.log_nonneg (by linarith)
    have h1 : ((2 * Y + 1 : ℕ) : ℝ) * ((3 * X : ℝ) / (Real.log (3 * X : ℝ)) ^ A') ≤
        3 * (Real.log (X : ℝ)) ^ (A / 2) * ((3 * X : ℝ) / (Real.log (3 * X : ℝ)) ^ A') := by
      have : (0 : ℝ) ≤ (3 * X : ℝ) / (Real.log (3 * X : ℝ)) ^ A' :=
        div_nonneg (by positivity) (Real.rpow_nonneg hL3 A')
      nlinarith [hY1]
    have h2 : 3 * (Real.log (X : ℝ)) ^ (A / 2) * ((3 * X : ℝ) / (Real.log (3 * X : ℝ)) ^ A') ≤
        3 * (Real.log (X : ℝ)) ^ (A / 2) * ((3 * X : ℝ) / (Real.log (X : ℝ)) ^ A') := by
      have hpos : (0 : ℝ) ≤ 3 * (Real.log (X : ℝ)) ^ (A / 2) := by positivity
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) hpos
    have h3 : 3 * (Real.log (X : ℝ)) ^ (A / 2) * ((3 * X : ℝ) / (Real.log (X : ℝ)) ^ A') =
        9 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (A / 2) / (Real.log (X : ℝ)) ^ A') := by ring
    have hquot : (Real.log (X : ℝ)) ^ (A / 2) / (Real.log (X : ℝ)) ^ A' =
        (Real.log (X : ℝ)) ^ (A / 2 - A') := (Real.rpow_sub hlogXpos (A / 2) A').symm
    have hexp' : A / 2 - A' = -(A + 1) := by dsimp [A']; ring
    rw [hexp', Real.rpow_neg (by linarith : (0 : ℝ) ≤ Real.log (X : ℝ))] at hquot
    have hLpow : (Real.log (X : ℝ)) ^ (A + 1) =
        (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ) := by
      rw [Real.rpow_add hlogXpos, Real.rpow_one]
    have hinv : ((Real.log (X : ℝ)) ^ A)⁻¹ =
        Real.log (X : ℝ) * ((Real.log (X : ℝ)) ^ (A + 1))⁻¹ := by
      have hLAn : (Real.log (X : ℝ)) ^ A ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlogXpos A)
      have hLn : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogXpos
      rw [hLpow]
      field_simp
    have hL9 : (9 : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 : Real.log 16384 ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hX16)
      have h2 : Real.log 16384 = 14 * Real.log 2 := by
        have : (16384 : ℝ) = 2 ^ (14 : ℕ) := by norm_num
        rw [this, Real.log_pow]
        norm_num
      linarith [Real.log_two_gt_d9]
    have hfinal : 9 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (A + 1))⁻¹ ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      rw [div_eq_mul_inv, hinv]
      have hpos : (0 : ℝ) ≤ (X : ℝ) * ((Real.log (X : ℝ)) ^ (A + 1))⁻¹ := by positivity
      nlinarith
    have hCD : 9 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (A / 2) / (Real.log (X : ℝ)) ^ A') =
        9 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (A + 1))⁻¹ := by rw [hquot]
    linarith [h1, h2, h3, hCD, hfinal]
  linarith [hsum, hkey]

end GoldbachRuns
end Conjectures.Goldbach
