import Goldbach.PowerSavingRankRangeAuxReindex
import Goldbach.MovingWindow
import Goldbach.MajorArcSqrtAuxCharacter
import Goldbach.PowerSavingGapAuxPrime

/-! Character variance for ordinary windows clipped to the support of the prime sum. -/

namespace Goldbach.PowerSavingRankRange

open Finset
open scoped Classical

noncomputable section

private def charError {d : ℕ} (χ : DirichletCharacter ℂ d) (lo hi : ℕ) : ℂ :=
  (∑ n ∈ Ioc lo hi, vM n * χ (n : ZMod d)) - (if χ = 1 then ((hi - lo : ℕ) : ℂ) else 0)

private lemma charError_sub_prefix {d lo hi : ℕ} (χ : DirichletCharacter ℂ d) (hle : lo ≤ hi) :
    charError χ lo hi = charError χ 0 hi - charError χ 0 lo := by
  have hsum : (∑ n ∈ Ioc 0 hi, vM n * χ (n : ZMod d)) =
      (∑ n ∈ Ioc 0 lo, vM n * χ (n : ZMod d)) + ∑ n ∈ Ioc lo hi, vM n * χ (n : ZMod d) := by
    rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc lo.zero_le hle]
  unfold charError
  rw [hsum, Nat.cast_sub hle]
  simp only [Nat.sub_zero]
  split_ifs <;> ring

private lemma character_prefix_bound (H : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (N : ℕ),
      3 ≤ X → d ≤ X → N ≤ 3 * X → ‖charError χ 0 N‖ ≤ K * Real.sqrt N * L X ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := majorArc_character_bound H
  refine ⟨9 * K + 1, by positivity, ?_⟩
  intro X d _ χ N hX hd hN
  have hL : 1 ≤ L X := PowerSavingGap.one_le_L X
  by_cases hshort : N < 2
  · interval_cases N
    · simp [charError]
    · have hI : Ioc (0 : ℕ) 1 = {1} := by decide
      have hmain : ‖charError χ 0 1‖ ≤ 1 := by
        rw [charError, hI, sum_singleton]
        split_ifs <;> simp [vM]
      refine hmain.trans ?_
      simp only [Nat.cast_one, Real.sqrt_one, mul_one]
      exact one_le_mul_of_one_le_of_one_le (by linarith only [hK]) (one_le_pow₀ hL)
  · have hXr : (3 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
    have hNr : (N : ℝ) ≤ 3 * x X := by unfold x; exact_mod_cast hN
    have hdr : (d : ℝ) ≤ x X := Nat.cast_le.mpr hd
    have harg : 2 * (d : ℝ) * N ≤ (2 * x X) ^ 3 := calc
      _ ≤ 2 * x X * (3 * x X) := by gcongr
      _ = 6 * x X ^ 2 := by ring
      _ ≤ (8 * x X) * x X ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hXr]) (sq_nonneg _)
      _ = _ := by ring
    have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo : 1 ≤ 2 * (d : ℝ) * N := by
      have hd₁ : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr (NeZero.pos d)
      have hN₁ : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
      nlinarith only [hd₁, hN₁, mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr hN₁)]
    have hlog := Real.log_le_log (by positivity : 0 < 2 * (d : ℝ) * N) harg
    rw [Real.log_pow] at hlog
    have hlog' : Real.log (2 * (d : ℝ) * N) ≤ 3 * L X := by
      norm_num at hlog
      unfold L
      linarith only [hlog]
    have hI : Ioc 0 N = Icc 1 N := by
      ext j
      simp only [mem_Ioc, mem_Icc]
      omega
    have he : e 0 = 1 := (Fourier.e_eq_one_iff 0).mpr ⟨0, by simp⟩
    have hone : expSum (fun _ => 1) N 0 = (N : ℂ) := by
      simp [expSum, he, Nat.card_Icc, nsmul_eq_mul]
    have hb := hbound d χ N 0 (by omega) (by norm_num)
    rw [hone] at hb
    simp only [expSum, mul_zero, he, mul_one, abs_zero, add_zero, Real.sqrt_one] at hb
    have hb' : ‖charError χ 0 N‖ ≤ K * Real.sqrt N * Real.log (2 * (d : ℝ) * N) ^ 2 := by
      rw [charError, hI, Nat.sub_zero]
      by_cases hc : χ = 1 <;> simpa only [hc, if_true, if_false] using hb
    refine hb'.trans ?_
    calc
      _ ≤ K * Real.sqrt N * (3 * L X) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hlo) hlog' 2) (by positivity)
      _ = 9 * K * Real.sqrt N * L X ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

private lemma character_interval_sq_le {d lo hi : ℕ} (χ : DirichletCharacter ℂ d)
    {K B : ℝ} (hK : 0 ≤ K) (hle : lo ≤ hi)
    (hlo : ‖charError χ 0 lo‖ ≤ K * Real.sqrt lo * B ^ 2)
    (hhi : ‖charError χ 0 hi‖ ≤ K * Real.sqrt hi * B ^ 2) :
    ‖charError χ lo hi‖ ^ 2 ≤ 4 * K ^ 2 * (hi : ℝ) * B ^ 4 := by
  have hroot := Real.sqrt_le_sqrt (show (lo : ℝ) ≤ hi from Nat.cast_le.mpr hle)
  have hlo' := hlo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hK) (sq_nonneg B))
  have hnorm : ‖charError χ lo hi‖ ≤ 2 * K * Real.sqrt hi * B ^ 2 := by
    rw [charError_sub_prefix χ hle]
    exact ((norm_sub_le _ _).trans (add_le_add hhi hlo')).trans_eq (by ring)
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg hi)]
  ring

/-- Bound the character error over the two clipped ends and the intervening full windows. -/
lemma clipped_character_bound (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d h : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      3 ≤ X → d ≤ h → 1 ≤ h → h ≤ X →
      (∑ s ∈ range (h + Y X),
        ‖(∑ n ∈ clippedWindow (Y X) h s, vM n * χ (n : ZMod d)) -
          (if χ = 1 then ((clippedWindow (Y X) h s).card : ℂ) else 0)‖ ^ 2) ≤
        C * x X * h * L X ^ 4 := by
  obtain ⟨K, hK, hprefix⟩ := character_prefix_bound H
  obtain ⟨C, hC, hmoving⟩ := movingWindowBound_log_four H
  refine ⟨64 * C + 36 * K ^ 2, by positivity, ?_⟩
  intro X d h _ χ hX hd hh₁ hhX
  have hY : Y X = 2 * X := rfl
  have hhY : h ≤ Y X := by omega
  have hx : (1 : ℝ) ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hinterval {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi ≤ 3 * X) :=
    character_interval_sq_le χ hK.le hle
      (hprefix X d χ lo hX (hd.trans hhX) (hle.trans hhi))
      (hprefix X d χ hi hX (hd.trans hhX) hhi)
  let B := 32 * C + 12 * K ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let E (s : ℕ) := ‖charError χ s (s + h)‖ ^ 2
  have hfull (N : ℕ) (hN : N ≤ Y X) :
      (∑ s ∈ range N, E s) ≤ B * (N : ℝ) * h * L X ^ 4 := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases hlarge : 3 ≤ N ∧ h ≤ N
      · let M := N / 2
        have hMN : M < N := by dsimp only [M]; omega
        have hlog : Real.log (2 * (N : ℝ)) ≤ 2 * L X := by
          have hNr : (N : ℝ) ≤ 2 * x X := by unfold x; exact_mod_cast (show N ≤ 2 * X by omega)
          have harg : 2 * (N : ℝ) ≤ (2 * x X) ^ 2 := calc
            _ ≤ 4 * x X := by linarith only [hNr]
            _ ≤ _ := by nlinarith only [hx, sq_nonneg (x X - 1)]
          have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
          have hl := Real.log_le_log (by positivity : 0 < 2 * (N : ℝ)) harg
          rw [Real.log_pow] at hl
          norm_num at hl
          unfold L
          linarith only [hl]
        have hlog₀ : 0 ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_nonneg (by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega); linarith)
        have hwindow : ∑ s ∈ Icc (N / 8) (3 * N), E s ≤
            C * (N : ℝ) * h * Real.log (2 * (N : ℝ)) ^ 4 := by
          have hdN : d ≤ N := hd.trans hlarge.2
          have hd' : d ≤ 4 * N ^ 2 := by nlinarith only [hdN, hlarge.1]
          simpa only [E, charError, Nat.add_sub_cancel_left] using
            hmoving N d h χ hlarge.1 hd' hh₁ hlarge.2
        have htail : (∑ s ∈ Ico M N, E s) ≤ (16 * C) * (N : ℝ) * h * L X ^ 4 := calc
          _ ≤ ∑ s ∈ Icc (N / 8) (3 * N), E s := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro s hs
            have := mem_Ico.mp hs
            exact mem_Icc.mpr (by dsimp only [M] at *; omega)
          _ ≤ C * (N : ℝ) * h * Real.log (2 * (N : ℝ)) ^ 4 := hwindow
          _ ≤ C * (N : ℝ) * h * (2 * L X) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hlog 4) (by positivity)
          _ = _ := by ring
        have hhalf : 2 * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * M ≤ N by dsimp [M]; omega)
        have hcombined : B * (M : ℝ) + 16 * C * (N : ℝ) ≤ B * (N : ℝ) := by
          have h₁ := mul_le_mul_of_nonneg_left hhalf hB
          have h₂ : 0 ≤ (B - 32 * C) * (N : ℝ) := by
            have hdiff : B - 32 * C = 12 * K ^ 2 := by dsimp only [B]; ring
            rw [hdiff]
            positivity
          linarith only [h₁, h₂]
        rw [← sum_range_add_sum_Ico E hMN.le]
        calc
          _ ≤ B * (M : ℝ) * h * L X ^ 4 + (16 * C) * (N : ℝ) * h * L X ^ 4 :=
            add_le_add (ih M hMN (hMN.le.trans hN)) htail
          _ = (B * (M : ℝ) + 16 * C * (N : ℝ)) * ((h : ℝ) * L X ^ 4) := by ring
          _ ≤ (B * (N : ℝ)) * ((h : ℝ) * L X ^ 4) :=
            mul_le_mul_of_nonneg_right hcombined (by positivity)
          _ = _ := by ring
      · have hsmall : N ≤ 2 * h := by omega
        calc
          _ ≤ ∑ _s ∈ range N, (12 * K ^ 2 * (h : ℝ) * L X ^ 4) := by
            refine sum_le_sum fun s hs => ?_
            have hsh : s + h ≤ 3 * h := by have := mem_range.mp hs; omega
            have hshr : ((s + h : ℕ) : ℝ) ≤ 3 * (h : ℝ) := by exact_mod_cast hsh
            refine (hinterval (show s ≤ s + h by omega) (by omega)).trans ?_
            calc
              _ ≤ 4 * K ^ 2 * (3 * (h : ℝ)) * L X ^ 4 := by gcongr
              _ = _ := by ring
          _ = 12 * K ^ 2 * (N : ℝ) * h * L X ^ 4 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
          _ ≤ _ := by gcongr; dsimp only [B]; linarith only [hC]
  let Eclip (s : ℕ) := ‖charError χ (min (Y X) (s - h)) (min (Y X) s)‖ ^ 2
  have hleft : (∑ s ∈ range h, Eclip s) ≤ 4 * K ^ 2 * x X * h * L X ^ 4 := by
    calc
      _ ≤ ∑ _s ∈ range h, (4 * K ^ 2 * x X * L X ^ 4) := by
        refine sum_le_sum fun s hs => ?_
        have hs' := mem_range.mp hs
        have hsr : (s : ℝ) ≤ x X := Nat.cast_le.mpr (hs'.le.trans hhX)
        simp only [Eclip, Nat.sub_eq_zero_of_le hs'.le, Nat.min_zero, min_eq_right (hs'.le.trans hhY)]
        refine (hinterval (Nat.zero_le s) (by omega)).trans ?_
        gcongr
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hright : (∑ s ∈ range h, Eclip (Y X + s)) ≤ 8 * K ^ 2 * x X * h * L X ^ 4 := by
    calc
      _ ≤ ∑ _s ∈ range h, (4 * K ^ 2 * (Y X : ℝ) * L X ^ 4) := by
        refine sum_le_sum fun s _ => ?_
        simp only [Eclip, min_eq_left (Nat.le_add_right (Y X) s)]
        exact hinterval (min_le_left _ _) (by omega)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, PowerSavingGap.cast_Y]; ring
  have hmiddle : (∑ s ∈ range (Y X - h), Eclip (h + s)) ≤ B * (Y X : ℝ) * h * L X ^ 4 := by
    calc
      _ = ∑ s ∈ range (Y X - h), E s := by
        refine sum_congr rfl fun s hs => ?_
        have hs' := mem_range.mp hs
        have hsy : s ≤ Y X := by omega
        have hsum : h + s ≤ Y X := by omega
        simp only [Eclip, E, Nat.add_sub_cancel_left, min_eq_right hsy, min_eq_right hsum]
        rw [Nat.add_comm h s]
      _ ≤ ∑ s ∈ range (Y X), E s :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hfull (Y X) le_rfl
  have hsplit : (∑ s ∈ range (Y X), Eclip s) =
      (∑ s ∈ range h, Eclip s) + ∑ s ∈ range (Y X - h), Eclip (h + s) := by
    simpa only [Nat.add_sub_of_le hhY] using sum_range_add Eclip h (Y X - h)
  suffices hclip : (∑ s ∈ range (h + Y X), Eclip s) ≤ (64 * C + 36 * K ^ 2) * x X * h * L X ^ 4 by
    refine Eq.trans_le (sum_congr rfl (fun s _ => ?_)) hclip
    by_cases hc : χ = 1 <;> simp [Eclip, charError, clippedWindow, Nat.card_Ioc, hc]
  rw [Nat.add_comm h (Y X), sum_range_add, hsplit]
  refine (add_le_add (add_le_add hleft hmiddle) hright).trans_eq ?_
  rw [PowerSavingGap.cast_Y]
  dsimp only [B]
  ring

end
end Goldbach.PowerSavingRankRange
