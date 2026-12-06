import MellinGoldbachWeights
import PositiveWindowDensity

namespace GoldbachBridge.GRHTransfer

open Finset Filter RoughReflection
open scoped BigOperators Classical

/-- Distinct smaller prime summands in the central part of the partition. -/
noncomputable def mellinCentralGoldbachPairs (X Y : ℕ) : Finset ℕ :=
  (mellinCentralPrimes X).filter fun p => (Y - p).Prime

/-- Even targets in the local interval with at least `K` central representations. -/
noncomputable def mellinMultiplicityTargets (X H : ℕ) (K : ℝ) : Finset ℕ :=
  (Ioc X (X + H)).filter fun Y => Even Y ∧ K ≤ ((mellinCentralGoldbachPairs X Y).card : ℝ)

theorem mellin_mem_multiplicity_targets {X H Y : ℕ} {K : ℝ} :
    Y ∈ mellinMultiplicityTargets X H K ↔ X < Y ∧ Y ≤ X + H ∧ Even Y ∧
      K ≤ ((mellinCentralGoldbachPairs X Y).card : ℝ) := by
  simp only [mellinMultiplicityTargets, mem_filter, mem_Ioc, and_assoc]

/-- Central representations that survive prescribed deletions of the first and second summands. -/
noncomputable def mellinSurvivingPairs (X Y : ℕ) (F1 F2 : Finset ℕ) : Finset ℕ :=
  (mellinCentralGoldbachPairs X Y).filter fun p => p ∉ F1 ∧ Y - p ∉ F2

/-- Even targets with at least `K` surviving central representations. -/
noncomputable def mellinSurvivingTargets (X H : ℕ) (F1 F2 : Finset ℕ) (K : ℝ) : Finset ℕ :=
  (Ioc X (X + H)).filter fun Y => Even Y ∧ K ≤ ((mellinSurvivingPairs X Y F1 F2).card : ℝ)

theorem mellin_mem_surviving_pairs {X Y p : ℕ} {F1 F2 : Finset ℕ} :
    p ∈ mellinSurvivingPairs X Y F1 F2 ↔
      p ∈ mellinCentralGoldbachPairs X Y ∧ p ∉ F1 ∧ Y - p ∉ F2 := by
  simp only [mellinSurvivingPairs, mem_filter]

theorem mellin_mem_surviving_targets {X H Y : ℕ} {F1 F2 : Finset ℕ} {K : ℝ} :
    Y ∈ mellinSurvivingTargets X H F1 F2 K ↔ X < Y ∧ Y ≤ X + H ∧ Even Y ∧
      K ≤ ((mellinSurvivingPairs X Y F1 F2).card : ℝ) := by
  simp only [mellinSurvivingTargets, mem_filter, mem_Ioc, and_assoc]

theorem mellin_central_pair_spec {X Y p : ℕ} (hXY : X ≤ Y)
    (hp : p ∈ mellinCentralGoldbachPairs X Y) :
    p.Prime ∧ (Y - p).Prime ∧ (X : ℝ) / 4 < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) / 2 ∧
      p + (Y - p) = Y := by
  obtain ⟨hmem, hqprime⟩ := mem_filter.mp hp
  obtain ⟨hprime, hlo, hhi⟩ := mellin_mem_central_primes hmem
  have hpX : p ≤ X := Nat.cast_le.mp (hhi.trans (by linarith only [show (0 : ℝ) ≤ X from Nat.cast_nonneg X]))
  exact ⟨hprime, hqprime, hlo, hhi, Nat.add_sub_of_le (hpX.trans hXY)⟩

private theorem mellin_target_even_of_pair {X Y p : ℕ} (hX : 8 ≤ X) (hXY : X < Y)
    (hp : p ∈ mellinCentralGoldbachPairs X Y) : Even Y := by
  obtain ⟨hprime, hqprime, hlo, hhi, hsum⟩ := mellin_central_pair_spec hXY.le hp
  have hX8 : (8 : ℝ) ≤ X := by exact_mod_cast hX
  have hY : (X : ℝ) < Y := Nat.cast_lt.mpr hXY
  have hp2 : 2 < p := by exact_mod_cast (show (2 : ℝ) < p by linarith only [hX8, hlo])
  have hpY : p ≤ Y := by omega
  have hq2 : 2 < Y - p := by
    have h : (2 : ℝ) < ((Y - p : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpY]
      linarith only [hX8, hY, hhi]
    exact_mod_cast h
  rw [← hsum]
  exact (hprime.odd_of_ne_two hp2.ne').add_odd (hqprime.odd_of_ne_two hq2.ne')

theorem mellin_central_pair_count_upper {X Y : ℕ} (hY : 0 < Y) (hlog : 128 ≤ Real.log X) :
    ((mellinCentralGoldbachPairs X Y).card : ℝ) ≤
      294960 * oddPrimeMultiplier Y * (X : ℝ) / (Real.log X)^2 := by
  have sub : mellinCentralGoldbachPairs X Y ⊆ (Ioc 0 X).filter (fun p => p.Prime ∧ (Y - p).Prime) := by
    intro p hp
    obtain ⟨hmem, hqprime⟩ := mem_filter.mp hp
    obtain ⟨hprime, _, hhi⟩ := mellin_mem_central_primes hmem
    have hpX : p ≤ X := Nat.cast_le.mp (hhi.trans (by linarith only [show (0 : ℝ) ≤ X from Nat.cast_nonneg X]))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, hpX⟩, hprime, hqprime⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans
    (by simpa only [zero_add] using shifted_prime_pair_count_upper Y 0 X hY hlog)

/-- The second moment on a translated target interval is bounded once its
length absorbs the square of the logarithm of its left endpoint. -/
theorem mellin_window_multiplier_second_moment {X H : ℕ} (hX : 2 ≤ X) (hlog : 1 ≤ Real.log X)
    (hwide : (Real.log X)^2 ≤ (H : ℝ)) (hH : H ≤ X) :
    (∑ Y ∈ Ioc X (X + H), (oddPrimeMultiplier Y)^2) ≤
      (57 * (Real.exp 1)^2) * (H : ℝ) := by
  let L := Real.log (X : ℝ)
  let y := ⌈4 * L⌉₊ + 2
  have hL : 1 ≤ L := hlog
  have hceil := Nat.le_ceil (4 * L)
  have hyCast : (y : ℝ) = (⌈4 * L⌉₊ : ℝ) + 2 := by simp [y]
  have hy : 3 ≤ y := by
    have hh : (3 : ℝ) ≤ y := by rw [hyCast]; linarith only [hL, hceil]
    exact_mod_cast hh
  have hXH : X + H ≤ X^2 := calc
    _ ≤ X + X := Nat.add_le_add_left hH X
    _ = 2 * X := by omega
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right X hX
  have hArg : 0 < ((X + H : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogUpper : Real.log ((X + H : ℕ) : ℝ) ≤ 2 * L := by
    have hTop : ((X + H : ℕ) : ℝ) ≤ (X : ℝ)^2 := by exact_mod_cast hXH
    simpa only [Real.log_pow, Nat.cast_ofNat, L] using Real.log_le_log hArg hTop
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hcutoff : Real.log ((X + H : ℕ) : ℝ) ≤ ((y : ℝ) - 2) * Real.log 2 :=
    hLogUpper.trans (calc
      _ = (4 * L) * (1 / 2) := by ring
      _ ≤ _ := by
        apply mul_le_mul _ hlog2 (by norm_num) _
        · rw [hyCast]
          linarith only [hceil]
        · rw [hyCast, add_sub_cancel_right]
          positivity)
  have hyUpper : (y : ℝ) ≤ 7 * L := by
    rw [hyCast]
    have hi := Nat.ceil_lt_add_one (show 0 ≤ 4 * L by linarith only [hL])
    linarith only [hi, hL]
  have hySquare : (y : ℝ)^2 ≤ 49 * (H : ℝ) := calc
    _ ≤ (7 * L)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hyUpper 2
    _ = 49 * L^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwide (by norm_num)
  calc
    _ ≤ (Real.exp 1)^2 * (8 * (H : ℝ) + (y : ℝ)^2) :=
      shifted_multiplier_second_moment X H y hy hcutoff
    _ ≤ (Real.exp 1)^2 * (57 * (H : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hySquare]) (sq_nonneg _)
    _ = _ := by ring

/-- A lower first moment for the surviving central representations gives a
positive fraction of even targets with multiplicity on the scale `X / (log X)^2`. -/
theorem mellin_surviving_density_of_mean {c : ℝ} (hc : 0 < c) :
    ∃ κ κ' : ℝ, 0 < κ ∧ 0 < κ' ∧ ∀ᶠ X : ℕ in atTop, ∀ (H : ℕ) (F1 F2 : Finset ℕ),
      (1 + Real.log (4 * (X : ℝ)))^2 ≤ (H : ℝ) → H ≤ X →
      c * (X : ℝ) * (H : ℝ) / (Real.log X)^2 ≤
        (∑ Y ∈ Ioc X (X + H), ((mellinSurvivingPairs X Y F1 F2).card : ℝ)) →
      κ * (H : ℝ) ≤
        ((mellinSurvivingTargets X H F1 F2 (κ' * (X : ℝ) / (Real.log X)^2)).card : ℝ) := by
  let B : ℝ := 294960 / (16 * c)
  let C : ℝ := 57 * (Real.exp 1)^2
  let κ : ℝ := 1 / (1024 * B^2 * C)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have logTendsto : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨κ, c / 4, hκ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (8 : ℕ), logTendsto.eventually_ge_atTop (128 : ℝ)]
    with X hX hlog
  intro H F1 F2 hwide hH hmean
  let L := Real.log (X : ℝ)
  let S := Ioc X (X + H)
  let F (Y : ℕ) : ℝ := (mellinSurvivingPairs X Y F1 F2).card
  let R := L^2 / (16 * c * (X : ℝ))
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have h128 : 128 ≤ L := hlog
  have hl : 0 < L := by linarith only [h128]
  have hR : 0 < R := by dsimp only [R]; positivity
  have hlog₄ : L ≤ Real.log (4 * (X : ℝ)) := Real.log_le_log hx (by linarith only [hx])
  have hwide₂ : L^2 ≤ (H : ℝ) := calc
    _ ≤ (1 + Real.log (4 * (X : ℝ)))^2 :=
      pow_le_pow_left₀ hl.le (by linarith only [hlog₄]) 2
    _ ≤ _ := hwide
  have hHpos : 0 < (H : ℝ) := (sq_pos_of_pos hl).trans_le hwide₂
  have hsize : (S.card : ℝ) ≤ 2 * (H : ℝ) := by
    simp only [S, Nat.card_Ioc, Nat.add_sub_cancel_left]
    linarith only [hHpos]
  have hmean' : (H : ℝ) / 16 ≤ ∑ Y ∈ S, F Y * R := calc
    _ = (c * (X : ℝ) * (H : ℝ) / L^2) * R := by
      dsimp only [R]
      field_simp [hc.ne', hx.ne', hl.ne']
    _ ≤ (∑ Y ∈ S, F Y) * R := mul_le_mul_of_nonneg_right hmean hR.le
    _ = _ := sum_mul S F R
  have hcap (Y : ℕ) (hY : Y ∈ S) : F Y * R ≤ B * oddPrimeMultiplier Y := by
    have hYpos := (Nat.zero_le _).trans_lt (mem_Ioc.mp hY).1
    have sub : mellinSurvivingPairs X Y F1 F2 ⊆ mellinCentralGoldbachPairs X Y := filter_subset ..
    have cardBound : F Y ≤ ((mellinCentralGoldbachPairs X Y).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card sub)
    calc
      _ ≤ (294960 * oddPrimeMultiplier Y * (X : ℝ) / L^2) * R :=
        mul_le_mul_of_nonneg_right (cardBound.trans (mellin_central_pair_count_upper hYpos h128)) hR.le
      _ = _ := by
        dsimp only [R, B]
        field_simp [hc.ne', hx.ne', hl.ne']
  have hsecond : (∑ Y ∈ S, (oddPrimeMultiplier Y)^2) ≤ C * (H : ℝ) :=
    mellin_window_multiplier_second_moment (by omega) (by linarith only [h128]) hwide₂ hH
  have hcount := density_from_local_second_moment S (fun Y => F Y * R) hHpos hB hC
    hsize hmean' hcap hsecond
  have hcontain : (S.filter fun Y => 1 / 64 ≤ F Y * R) ⊆
      mellinSurvivingTargets X H F1 F2 ((c / 4) * (X : ℝ) / L^2) := by
    intro Y hY
    obtain ⟨hYS, hf⟩ := mem_filter.mp hY
    have hrep : (c / 4) * (X : ℝ) / L^2 ≤ F Y := by
      have hh := (le_div_iff₀ (show 0 < 16 * c * (X : ℝ) by positivity)).mp
        (show (1 : ℝ) / 64 ≤ (F Y * L^2) / (16 * c * (X : ℝ)) by
          simpa only [R, ← mul_div_assoc] using hf)
      exact (div_le_iff₀ (sq_pos_of_pos hl)).mpr (by nlinarith only [hh])
    have hFpos : 0 < F Y := (by positivity : 0 < (c / 4) * (X : ℝ) / L^2).trans_le hrep
    obtain ⟨p, hp⟩ := card_pos.mp (Nat.cast_pos.mp hFpos)
    have hp' := (mellin_mem_surviving_pairs.mp hp).1
    exact mem_filter.mpr ⟨hYS, mellin_target_even_of_pair hX (mem_Ioc.mp hYS).1 hp', hrep⟩
  calc
    _ = (H : ℝ) / (1024 * B^2 * C) := by dsimp only [κ]; ring
    _ ≤ ((S.filter fun Y => 1 / 64 ≤ F Y * R).card : ℝ) := hcount
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hcontain)

/-- A lower first moment for all central Goldbach representations forces a
positive fraction of even targets to have multiplicity on the scale `X / (log X)^2`. -/
theorem mellin_goldbach_density_of_mean {c : ℝ} (hc : 0 < c) :
    ∃ κ κ' : ℝ, 0 < κ ∧ 0 < κ' ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      (1 + Real.log (4 * (X : ℝ)))^2 ≤ (H : ℝ) → H ≤ X →
      c * (X : ℝ) * (H : ℝ) / (Real.log X)^2 ≤
        (∑ Y ∈ Ioc X (X + H), ((mellinCentralGoldbachPairs X Y).card : ℝ)) →
      κ * (H : ℝ) ≤ ((mellinMultiplicityTargets X H (κ' * (X : ℝ) / (Real.log X)^2)).card : ℝ) := by
  obtain ⟨κ, κ', hκ, hκ', h⟩ := mellin_surviving_density_of_mean hc
  refine ⟨κ, κ', hκ, hκ', h.mono ?_⟩
  intro X bound H hwidth hH hmean
  have hmean' : c * (X : ℝ) * (H : ℝ) / (Real.log X)^2 ≤
      ∑ Y ∈ Ioc X (X + H), ((mellinSurvivingPairs X Y ∅ ∅).card : ℝ) := by
    simpa [mellinSurvivingPairs] using hmean
  simpa [mellinSurvivingTargets, mellinMultiplicityTargets, mellinSurvivingPairs] using
    bound H ∅ ∅ hwidth hH hmean'

end GoldbachBridge.GRHTransfer
