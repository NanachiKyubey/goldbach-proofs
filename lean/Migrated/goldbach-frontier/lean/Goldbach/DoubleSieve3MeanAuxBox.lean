import Goldbach.DoubleSieve3MeanAuxBasic
import Goldbach.SieveRange3MeanAuxWindow

/-! # Double sieve 3, module M2m: iterated prime boxes

Parameterized copy of `DoubleSieveMeanAuxBox` (`300 → 524`, `40 → 68`, `θ = 17/131`): iterated prime
boxes with distinct primes in the cells `[b/524, (b+1)/524)` converge to the iterated box integrals
`ds3IntBox`. All declarations are in the namespace `Goldbach.Ds3M2m`. -/

namespace Goldbach.Ds3M2m

open Finset Filter MeasureTheory
open GoldbachBridge.RoughReflection
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open Goldbach.SieveRange3Mean (window_uniform)
open scoped Classical Interval Topology

noncomputable section

lemma cell_eq_iff {X q b : ℕ} (hX : 1 < X) (hq : 0 < q) :
    ds3Cell X q = b ↔
      (b : ℝ) / 524 ≤ primeExponent X q ∧ primeExponent X q < ((b : ℝ) + 1) / 524 := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos hx
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hv : 0 ≤ 524 * Real.log (q : ℝ) / Real.log (X : ℝ) := by positivity
  unfold ds3Cell primeExponent x
  rw [Nat.floor_eq_iff hv]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 524)]
      rw [mul_div_assoc] at h1
      linarith
    · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 524)]
      rw [mul_div_assoc] at h2
      linarith
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 524)] at h1
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 524)] at h2
    rw [mul_div_assoc]
    constructor <;> linarith

lemma cell_eq_iff_pow {X q b : ℕ} (hX : 1 < X) (hq : 0 < q) :
    ds3Cell X q = b ↔ x X ^ ((b : ℝ) / 524) ≤ q ∧ (q : ℝ) < x X ^ (((b : ℝ) + 1) / 524) := by
  have hx : 1 < x X := by unfold x; exact_mod_cast hX
  rw [cell_eq_iff hX hq, le_primeExponent_iff hx hq, ← not_le, le_primeExponent_iff hx hq, not_le]

/-- The primes of one cell, before excluding the primes already used. -/
def cellPrimes (X b : ℕ) : Finset ℕ :=
  (Icc (sr2Z X ds3Theta) (Y X)).filter fun q => q.Prime ∧ ds3Cell X q = b

lemma primeBox_cons (X : ℕ) (g : ℝ → ℝ) (b : ℕ) (bs seen : List ℕ) (s : ℝ) :
    ds3PrimeBox X g (b :: bs) seen s =
      ∑ q ∈ (cellPrimes X b).filter (fun q => q ∉ seen),
        ds3PrimeBox X g bs (q :: seen) (s - primeExponent X q) / q := by
  rw [ds3PrimeBox, cellPrimes, filter_filter]
  apply sum_congr _ fun _ _ => rfl
  ext q
  simp only [mem_filter]
  tauto

lemma intBox_cons (g : ℝ → ℝ) (b : ℕ) (bs : List ℕ) (s : ℝ) :
    ds3IntBox g (b :: bs) s = ∫ u in (b : ℝ) / 524..((b : ℝ) + 1) / 524, ds3IntBox g bs (s - u) / u :=
  rfl

lemma exponent_of_cellPrimes {X b q : ℕ} (hX : 1 < X) (hq : q ∈ cellPrimes X b) :
    (b : ℝ) / 524 ≤ primeExponent X q ∧ primeExponent X q < ((b : ℝ) + 1) / 524 := by
  obtain ⟨-, hp, hc⟩ := mem_filter.mp hq
  exact (cell_eq_iff hX hp.pos).mp hc

lemma intBox_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ bs : List ℕ, (∀ b ∈ bs, 1 ≤ b) → Continuous (ds3IntBox g bs)
  | [], _ => hg
  | b :: bs, hb => by
    have ih := intBox_continuous hg bs (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb b List.mem_cons_self
    have ha : (0 : ℝ) < b / 524 := by positivity
    have heq : ds3IntBox g (b :: bs) = fun s => ∫ u in (b : ℝ) / 524..((b : ℝ) + 1) / 524,
        ds3IntBox g bs (s - u) / max u ((b : ℝ) / 524) := by
      funext s
      rw [intBox_cons]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      simp only [max_eq_left hu.1]
    rw [heq]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    show Continuous fun p : ℝ × ℝ => ds3IntBox g bs (p.1 - p.2) / max p.2 ((b : ℝ) / 524)
    exact (ih.comp (continuous_fst.sub continuous_snd)).div (continuous_snd.max continuous_const)
      (fun p => (lt_of_lt_of_le ha (le_max_right _ _)).ne')

lemma sum_inv_eq_le {S : Finset ℕ} {c : ℝ} (hc : 0 < c) (h : ∀ q ∈ S, (q : ℝ) = c) :
    (∑ q ∈ S, (q : ℝ)⁻¹) ≤ c⁻¹ := by
  have hcard : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact_mod_cast (h a ha).trans (h b hb).symm
  rw [sum_congr rfl fun q hq => by rw [h q hq], sum_const, nsmul_eq_mul]
  have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  nlinarith

lemma weighted_sum_difference_le' {A B : Finset ℕ} {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ q ∈ A ∪ B, |f q| ≤ M * (q : ℝ)⁻¹) :
    |(∑ q ∈ A, f q) - (∑ q ∈ B, f q)| ≤
      M * ((∑ q ∈ A \ B, (q : ℝ)⁻¹) + (∑ q ∈ B \ A, (q : ℝ)⁻¹)) := by
  have hA := sum_union (f := f) (disjoint_sdiff_inter A B)
  have hB := sum_union (f := f) (disjoint_sdiff_inter B A)
  rw [sdiff_union_inter] at hA hB
  rw [hA, hB, inter_comm B A, add_sub_add_right_eq_sub, mul_add, mul_sum, mul_sum]
  have h := abs_sub_le (∑ q ∈ A \ B, f q) 0 (∑ q ∈ B \ A, f q)
  refine (by simpa only [sub_zero, zero_sub, abs_neg] using h :
    |(∑ q ∈ A \ B, f q) - (∑ q ∈ B \ A, f q)| ≤
      |∑ q ∈ A \ B, f q| + |∑ q ∈ B \ A, f q|).trans ?_
  exact add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => hf q (mem_union_left _ (mem_sdiff.mp hq).1)))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => hf q (mem_union_right _ (mem_sdiff.mp hq).1)))

/-- A cell differs from the half-open power window by at most its two endpoint primes. -/
lemma cell_window_difference {X b : ℕ} (hX : 1 < X) (hb : 68 ≤ b) (hb' : b ≤ 523)
    {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ q ∈ cellPrimes X b ∪ primeReciprocalWindow X ((b : ℝ) / 524) (((b : ℝ) + 1) / 524),
      |f q| ≤ M * (q : ℝ)⁻¹) :
    |(∑ q ∈ cellPrimes X b, f q) -
      (∑ q ∈ primeReciprocalWindow X ((b : ℝ) / 524) (((b : ℝ) + 1) / 524), f q)| ≤
        M * (2 * (x X ^ ((b : ℝ) / 524))⁻¹) := by
  have hx : 1 < x X := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x X := by linarith
  set a := (b : ℝ) / 524 with ha
  set a' := ((b : ℝ) + 1) / 524 with ha'
  have haa' : a ≤ a' := by rw [ha, ha']; linarith
  have hta : ds3Theta ≤ a := by
    rw [ha]; unfold ds3Theta
    have : (68 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have ha1 : a' ≤ 1 := by
    rw [ha']
    have : (b : ℝ) ≤ 523 := by exact_mod_cast hb'
    linarith
  have hpa : 0 < x X ^ a := Real.rpow_pos_of_pos hx0 _
  refine (weighted_sum_difference_le' hf).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have h1 : (∑ q ∈ cellPrimes X b \ primeReciprocalWindow X a a', (q : ℝ)⁻¹) ≤ (x X ^ a)⁻¹ := by
    apply sum_inv_eq_le hpa
    intro q hq
    obtain ⟨hC, hW⟩ := mem_sdiff.mp hq
    obtain ⟨-, hp, hc⟩ := mem_filter.mp hC
    obtain ⟨hlo, hhi⟩ := (cell_eq_iff_pow hX hp.pos).mp hc
    have : ¬ x X ^ a < q := fun h => hW (mem_primeReciprocalWindow.mpr ⟨h, hhi.le, hp⟩)
    exact le_antisymm (not_lt.mp this) hlo
  have h2 : (∑ q ∈ primeReciprocalWindow X a a' \ cellPrimes X b, (q : ℝ)⁻¹) ≤ (x X ^ a)⁻¹ := by
    refine (sum_inv_eq_le (Real.rpow_pos_of_pos hx0 a') ?_).trans
      (inv_anti₀ hpa (Real.rpow_le_rpow_of_exponent_le hx.le haa'))
    intro q hq
    obtain ⟨hW, hC⟩ := mem_sdiff.mp hq
    obtain ⟨hlo, hhi, hp⟩ := mem_primeReciprocalWindow.mp hW
    have hZ : sr2Z X ds3Theta ≤ q := by
      apply Nat.ceil_le.mpr
      exact (Real.rpow_le_rpow_of_exponent_le hx.le hta).trans hlo.le
    have hY : q ≤ Y X := by
      have : (q : ℝ) ≤ x X :=
        hhi.trans ((Real.rpow_le_rpow_of_exponent_le hx.le ha1).trans_eq (Real.rpow_one _))
      have : q ≤ X := by unfold x at this; exact_mod_cast this
      unfold Y; omega
    have hnot : ¬ ds3Cell X q = b := fun h => hC (mem_filter.mpr ⟨mem_Icc.mpr ⟨hZ, hY⟩, hp, h⟩)
    rw [cell_eq_iff_pow hX hp.pos, not_and_or] at hnot
    rcases hnot with h | h
    · exact absurd hlo.le h
    · exact le_antisymm hhi (not_lt.mp h)
  linarith

/-- Distinct-prime boxes converge to the iterated integrals, uniformly in the shift and in a
bounded list of excluded primes. -/
lemma box_uniform {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ bs : List ℕ, (∀ b ∈ bs, 68 ≤ b ∧ b ≤ 523) →
    ∀ (s₁ s₂ : ℝ) (K : ℕ) {ε : ℝ}, 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ s ∈ Set.Icc s₁ s₂, ∀ seen : List ℕ, seen.length ≤ K →
      |ds3PrimeBox X g bs seen s - ds3IntBox g bs s| ≤ ε
  | [], _, s₁, s₂, K, ε, hε => Eventually.of_forall fun X s _ seen _ => by
      simp [ds3PrimeBox, ds3IntBox, hε.le]
  | b :: bs, hb, s₁, s₂, K, ε, hε => by
    have hbb := hb b List.mem_cons_self
    have hbs : ∀ c ∈ bs, 68 ≤ c ∧ c ≤ 523 := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    set a := (b : ℝ) / 524 with ha
    set a' := ((b : ℝ) + 1) / 524 with ha'
    have hb40 : (68 : ℝ) ≤ b := by exact_mod_cast hbb.1
    have ha0 : 0 < a := by rw [ha]; positivity
    have haa' : a < a' := by rw [ha, ha']; linarith
    set G := ds3IntBox g bs with hGdef
    have hGc : Continuous G := intBox_continuous hg bs (fun c hc => by
      have := (hbs c hc).1
      omega)
    let Kc := Set.Icc (s₁ - a') (s₂ - a)
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := s₁ - a') (b := s₂ - a)).bddAbove_image
      (hGc.continuousOn.abs)
    set M := max M₀ 0 with hMdef
    have hM : ∀ v ∈ Kc, |G v| ≤ M := fun v hv => (hM₀ ⟨v, hv, rfl⟩).trans (le_max_left _ _)
    have hM0 : 0 ≤ M := le_max_right _ _
    set Ml := Real.log (a' / a) with hMl
    have hMl0 : 0 < Ml := Real.log_pos ((one_lt_div ha0).mpr haa')
    set ε₁ := ε / (4 * (Ml + 3)) with hε₁
    have hε₁0 : 0 < ε₁ := by positivity
    have hIH := box_uniform hg bs hbs (s₁ - a') (s₂ - a) (K + 1) hε₁0
    have hwin := window_uniform ha0 haa' hGc s₁ s₂ (show 0 < ε / 4 by positivity)
    have hmass := prime_reciprocal_window_tendsto ha0 haa'
    have hpow : Tendsto (fun X : ℕ => ((K : ℝ) + 2) * M * (x X ^ a)⁻¹) atTop (𝓝 0) := by
      have h : Tendsto (fun X : ℕ => (x X ^ a)⁻¹) atTop (𝓝 0) :=
        ((tendsto_rpow_atTop ha0).comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
      simpa only [mul_zero] using h.const_mul (((K : ℝ) + 2) * M)
    filter_upwards [hIH, hwin, hmass.eventually_lt_const (lt_add_one Ml),
      hpow.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity),
      eventually_gt_atTop (1 : ℕ)] with X hXIH hXwin hXmass hXpow hX
    intro s hs seen hseen
    have hx : 1 < x X := by unfold x; exact_mod_cast hX
    have hx0 : 0 < x X := by linarith
    have hpa : 0 < x X ^ a := Real.rpow_pos_of_pos hx0 _
    set C := cellPrimes X b with hCdef
    set W := primeReciprocalWindow X a a' with hWdef
    have hrange {q : ℕ} (hq : q ∈ C ∪ W) : s - primeExponent X q ∈ Kc := by
      rcases mem_union.mp hq with hq | hq
      · obtain ⟨h1, h2⟩ := exponent_of_cellPrimes hX hq
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · obtain ⟨hlo, hhi, hp⟩ := mem_primeReciprocalWindow.mp hq
        have h1 := ((primeExponent_lt_iff hx hp.pos).mpr hlo).le
        have h2 := (primeExponent_le_iff hx hp.pos).mpr hhi
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hfG : ∀ q ∈ C ∪ W, |G (s - primeExponent X q) / q| ≤ M * (q : ℝ)⁻¹ := by
      intro q hq
      rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hM _ (hrange hq)) (by positivity)
    have hdiff := cell_window_difference hX hbb.1 hbb.2 hM0 hfG
    have hCmass : (∑ q ∈ C, (q : ℝ)⁻¹) ≤ Ml + 3 := by
      have h := cell_window_difference hX hbb.1 hbb.2 zero_le_one
        (f := fun q => (q : ℝ)⁻¹) (fun q _ => by
          rw [one_mul, abs_of_nonneg (by positivity)])
      have hinv : (x X ^ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hx.le ha0.le)
      have hW' : (∑ q ∈ W, (q : ℝ)⁻¹) < Ml + 1 := by simpa only [one_div] using hXmass
      have := (abs_le.mp h).2
      linarith
    have hqpos {q : ℕ} (hq : q ∈ C) : x X ^ a ≤ q := by
      obtain ⟨-, hp, hc⟩ := mem_filter.mp hq
      exact ((cell_eq_iff_pow hX hp.pos).mp hc).1
    -- the four errors
    have hT1 : |(∑ q ∈ C.filter (fun q => q ∉ seen), ds3PrimeBox X g bs (q :: seen)
          (s - primeExponent X q) / q) -
        ∑ q ∈ C.filter (fun q => q ∉ seen), G (s - primeExponent X q) / q| ≤ ε₁ * (Ml + 3) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ q ∈ C.filter (fun q => q ∉ seen), ε₁ * (q : ℝ)⁻¹ := by
            refine sum_le_sum fun q hq => ?_
            have hqC := (mem_filter.mp hq).1
            rw [← sub_div, div_eq_mul_inv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact hXIH _ (hrange (mem_union_left _ hqC)) (q :: seen)
              (by simp only [List.length_cons]; omega)
        _ ≤ ∑ q ∈ C, ε₁ * (q : ℝ)⁻¹ :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = ε₁ * ∑ q ∈ C, (q : ℝ)⁻¹ := (mul_sum _ _ _).symm
        _ ≤ ε₁ * (Ml + 3) := mul_le_mul_of_nonneg_left hCmass hε₁0.le
    have hT2 : |(∑ q ∈ C.filter (fun q => q ∉ seen), G (s - primeExponent X q) / q) -
        ∑ q ∈ C, G (s - primeExponent X q) / q| ≤ K * M * (x X ^ a)⁻¹ := by
      rw [← sum_filter_add_sum_filter_not C (fun q => q ∉ seen)
        (fun q => G (s - primeExponent X q) / q), sub_add_cancel_left, abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hcard : (C.filter (fun q => ¬ q ∉ seen)).card ≤ K := by
        refine le_trans (card_le_card ?_) ((List.toFinset_card_le seen).trans hseen)
        intro q hq
        simpa using (mem_filter.mp hq).2
      calc _ ≤ ∑ q ∈ C.filter (fun q => ¬ q ∉ seen), M * (x X ^ a)⁻¹ := by
            refine sum_le_sum fun q hq => ?_
            have hqC := (mem_filter.mp hq).1
            refine (hfG q (mem_union_left _ hqC)).trans ?_
            exact mul_le_mul_of_nonneg_left (inv_anti₀ hpa (hqpos hqC)) hM0
        _ = (C.filter (fun q => ¬ q ∉ seen)).card * (M * (x X ^ a)⁻¹) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ K * (M * (x X ^ a)⁻¹) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = _ := by ring
    have hT4 := hXwin s hs
    rw [primeBox_cons, intBox_cons, ← hGdef]
    have hsum : ε₁ * (Ml + 3) = ε / 4 := by
      rw [hε₁]
      field_simp
    have hend : K * M * (x X ^ a)⁻¹ + M * (2 * (x X ^ a)⁻¹) < ε / 4 := by
      have : K * M * (x X ^ a)⁻¹ + M * (2 * (x X ^ a)⁻¹) = ((K : ℝ) + 2) * M * (x X ^ a)⁻¹ := by
        ring
      rw [this]
      exact hXpow
    set PB := ∑ q ∈ C.filter (fun q => q ∉ seen),
      ds3PrimeBox X g bs (q :: seen) (s - primeExponent X q) / q
    set S1 := ∑ q ∈ C.filter (fun q => q ∉ seen), G (s - primeExponent X q) / q
    set S2 := ∑ q ∈ C, G (s - primeExponent X q) / q
    set S3 := ∑ q ∈ W, G (s - primeExponent X q) / q
    set I := ∫ u in a..a', G (s - u) / u
    have e1 := abs_le.mp hT1
    have e2 := abs_le.mp hT2
    have e3 := abs_le.mp hdiff
    have e4 := abs_le.mp hT4
    rw [abs_le]
    constructor <;> linarith

end
end Goldbach.Ds3M2m
