import Mathlib

-- Fourier coefficient expansion follows TranswarpDrive, PR 158, Apache-2.0.
-- The binary-shift counting argument is adapted from zerofancy, PR 4220,
-- a8f9c87999b5982282898bd4b0e256b900de1d28, Apache-2.0.
-- child 1 zh: 选取统一的截断素数和与宽主弧，使主弧实系数低于固定正线性门槛的偶目标至多为规模的二十五分之十八次幂量级。
-- child 1 en: Choose a prime cutoff and major arcs of polynomial width so that at most O(X^(18/25)) even targets have a major coefficient below a positive linear floor.
-- child 2 zh: 对所有允许的素数截断和分母上限，次弧系数达到正线性门槛的频率数至多为 O(X^(7/10) log^9 X)。
-- child 2 en: Bound the number of large minor-arc coefficients by O(X^(7/10) log^9 X), uniformly over all allowed prime and denominator cutoffs.

open Finset Filter MeasureTheory
open scoped BigOperators Topology

set_option maxHeartbeats 6000000 in
theorem Conjectures.Cuts.Cut369e8da9bff6201c9c2f998e
    (hJ : by
    classical
    let wave := fun (v : ℝ) => Complex.exp (((2*Real.pi*v : ℝ):ℂ)*Complex.I)
    let weight := fun (Y k : ℕ) => if Y<k then (if Nat.Prime k then Real.log k else 0) else 0
    let f := fun (S Y m : ℕ) (t : ℝ) =>
      (∑ k ∈ Finset.range (S+1), ((weight Y k : ℝ):ℂ)*wave ((k:ℝ)*t))^2 * wave (-(m:ℝ)*t)
    let arcs := fun (S P : ℕ) => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤P ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/q| ≤ (P:ℝ)/((q:ℝ)*S)}
    let J := fun (S Y P m : ℕ) => intervalIntegral ((arcs S P).indicator (f S Y m)) 0 1 MeasureTheory.volume
    exact ∃ a K : ℝ, 0<a ∧ 0<K ∧ ∀ᶠ S : ℕ in Filter.atTop, ∃ Y<S, ∃ P : ℕ,
        (S:ℝ)^(3/10:ℝ) ≤ P ∧ (P:ℝ) ≤ (S:ℝ)^(2/5:ℝ) ∧
          (((Finset.Icc (S/2) S).filter (fun n => Even n ∧ (J S Y P n).re < a*S)).card:ℝ)
            ≤ K*(S:ℝ)^(18/25:ℝ))
    (hU : by
    classical
    let wave := fun (v : ℝ) => Complex.exp (((2*Real.pi*v : ℝ):ℂ)*Complex.I)
    let weight := fun (Y k : ℕ) => if Y<k then (if Nat.Prime k then Real.log k else 0) else 0
    let f := fun (S Y m : ℕ) (t : ℝ) =>
      (∑ k ∈ Finset.range (S+1), ((weight Y k : ℝ):ℂ)*wave ((k:ℝ)*t))^2 * wave (-(m:ℝ)*t)
    let arcs := fun (S P : ℕ) => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤P ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/q| ≤ (P:ℝ)/((q:ℝ)*S)}
    let U := fun (S Y P m : ℕ) => intervalIntegral ((arcs S P)ᶜ.indicator (f S Y m)) 0 1 MeasureTheory.volume
    exact ∀ a : ℝ, 0<a → ∃ D : ℝ, 0<D ∧ ∀ᶠ S : ℕ in Filter.atTop, ∀ Y<S, ∀ P : ℕ,
        (S:ℝ)^(3/10:ℝ) ≤ P → P ≤ S → ∀ M : ℕ,
          (((Finset.range M).filter (fun n => a*S ≤ ‖U S Y P n‖)).card:ℝ)
            ≤ D*(Real.log S)^9*(S:ℝ)^(7/10:ℝ)) : (
by
  classical
  exact let G := fun m : ℕ => ((Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, let L := Nat.log 2 X / 2; let E := (Finset.Ico X (2*X)).filter (fun n => Even n ∧ ∃ e ∈ Finset.Icc 1 L, (G (n-2^e):ℝ) < c*(X:ℝ)/(Real.log (X:ℝ))^2); (E.card:ℝ) ≤ C*(X:ℝ)^((3:ℝ)/4)
) := by
  classical
  let G (m : ℕ) : ℕ :=
    ((Icc 2 m).filter (fun p => p.Prime ∧ (m - p).Prime)).card

  let sparse (k : ℝ) (m : ℕ) : Prop := Even m ∧ (G m : ℝ) * (Real.log m)^2 < k*m

  let wave (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

  -- Finite coefficient expansion adapted from WindowBessel.ExceptionalCoefficients
  -- in EstermannAlmostAllPolylog (TranswarpDrive, PR 158, Apache-2.0).
  have wave_add (u v : ℝ) : wave (u + v) = wave u * wave v := by
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

  have wave_mode (m : ℤ) :
      (∫ t in (0 : ℝ)..1, wave ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
    by_cases hm : m = 0
    · subst m
      simp [wave]
    let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
    have he (t : ℝ) : wave ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
      unfold wave c
      congr 1
      push_cast
      ring
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast hm)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

  have coefficient_le_count (w : ℕ → ℝ) (n Y : ℕ)
      (hw : ∀ k, 0 ≤ w k) (hlim : ∀ k ≤ n, w k ≤ Real.log n)
      (hprime : ∀ k, ¬ k.Prime → w k = 0) :
      (∫ t in (0 : ℝ)..1, (∑ k ∈ range (Y+1), (w k : ℂ)*wave ((k : ℝ)*t))^2 *
        wave (-(n:ℝ)*t)).re ≤ (G n : ℝ) * (Real.log n)^2 := by
    classical
    let I := range (Y+1)
    let term := fun (k j : ℕ) (t : ℝ) =>
      ((w k : ℂ) * (w j : ℂ)) * wave (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
    have hcont (k j : ℕ) : Continuous (term k j) := by dsimp [term, wave]; fun_prop
    have hpoint (t : ℝ) : (∑ k ∈ I, (w k : ℂ) * wave ((k : ℝ) * t)) ^ 2 *
        wave (-(n : ℝ) * t) = ∑ k ∈ I, ∑ j ∈ I, term k j t := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl (fun k _ => sum_congr rfl (fun j _ => ?_))
      dsimp [term]
      push_cast
      rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
        wave_add, wave_add]
      ring
    change (∫ t in (0:ℝ)..1, (∑ k ∈ I, (w k : ℂ) * wave ((k : ℝ) * t))^2 *
      wave (-(n:ℝ)*t)).re ≤ _
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum (fun k _ =>
      (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont _ j).intervalIntegrable _ _)]
    simp only [term, intervalIntegral.integral_const_mul, wave_mode, mul_ite, mul_one, mul_zero,
      Complex.re_sum]
    let S := (Icc 2 n).filter (fun p => p.Prime ∧ (n-p).Prime)
    have hrow (k : ℕ) : (∑ j ∈ I, (if (k : ℤ) + ↑j - ↑n = 0 then
        (↑(w k) * ↑(w j) : ℂ) else 0).re) ≤
        if k ∈ S then (Real.log n)^2 else 0 := by
      by_cases hk : k ≤ n
      · have heq (j : ℕ) : (k : ℤ) + ↑j - ↑n = 0 ↔ n-k = j := by omega
        simp only [heq, apply_ite Complex.re, Complex.zero_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Finset.sum_ite_eq]
        by_cases hs : k ∈ S
        · rw [ite_eq_left hs]
          split_ifs
          · exact (mul_le_mul (hlim k hk) (hlim (n-k) (Nat.sub_le _ _)) (hw _)
              (Real.log_natCast_nonneg _)).trans_eq (sq _).symm
          · positivity
        · rw [ite_eq_right hs]
          have hzero : w k * w (n-k) = 0 := by
            by_cases hp : k.Prime
            · have hq : ¬ (n-k).Prime := fun hq => hs (mem_filter.mpr
                  ⟨mem_Icc.mpr ⟨hp.two_le,hk⟩,hp,hq⟩)
              simp [hprime _ hq]
            · simp [hprime _ hp]
          simp [hzero]
      · have heq (j : ℕ) : ¬ (k : ℤ) + ↑j - ↑n = 0 := by omega
        simp only [heq, ite_false, Complex.zero_re, sum_const_zero]
        split_ifs <;> positivity
    refine (sum_le_sum (fun k _ => hrow k)).trans ?_
    rw [← Finset.sum_filter]
    have hs : I.filter (fun k => k ∈ S) ⊆ S := fun k hk => (mem_filter.mp hk).2
    simpa [G,S] using (sum_le_sum_of_subset_of_nonneg (f := fun _ : ℕ => (Real.log n)^2) hs
      (fun _ _ _ => sq_nonneg _))

  let lowShifts (k : ℝ) (X : ℕ) : Finset ℕ :=
    (Ico X (2*X)).filter fun n => Even n ∧ ∃ e ∈ Icc 1 (Nat.log 2 X / 2),
      (G (n-2^e):ℝ) < k*X/(Real.log X)^2

  have sparse_of_low {X m : ℕ} (hX : 2 ≤ X) (hm₁ : X ≤ m) (hm₂ : m ≤ 2*X)
      {k : ℝ} (hk : 0 < k) (hp : (G m : ℝ) < (k/4)*X/(Real.log X)^2) (he : Even m) :
      sparse k m := by
    have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
    have hx' : 0 < (X:ℝ) := by linarith
    have hm : 0 < (m:ℝ) := hx'.trans_le (by exact_mod_cast hm₁)
    have hlog := Real.log_pos (show (1:ℝ) < X by linarith)
    have bound : Real.log (m:ℝ) ≤ 2*Real.log X := by
      have h := Real.log_le_log hm (show (m:ℝ) ≤ 2*(X:ℝ) by exact_mod_cast hm₂)
      rw [Real.log_mul (by norm_num) hx'.ne'] at h
      linarith only [h, Real.log_le_log (by norm_num : (0:ℝ)<2) hx]
    have b := pow_le_pow_left₀ (Real.log_natCast_nonneg m) bound 2
    have a := (lt_div_iff₀ (sq_pos_of_pos hlog)).mp hp
    refine ⟨he,?_⟩
    calc
      _ ≤ (G m:ℝ)*(2*Real.log X)^2 := mul_le_mul_of_nonneg_left b (by positivity)
      _ < k*(X:ℝ) := by linarith only [a]
      _ ≤ k*(m:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hm₁) hk.le

  -- Binary shifts and the square-root edge adapted from PR 4220 (Apache-2.0).
  have low_shift_card {k : ℝ} (hk : 0 < k) {X : ℕ} (hX : 2 ≤ X) :
      (lowShifts (k/4) X).card ≤ Nat.sqrt X + (Nat.log 2 X / 2) *
        ((Finset.Icc X (2 * X)).filter (sparse k)).card := by
    let I := Icc 1 (Nat.log 2 X / 2)
    let E := (Finset.Icc X (2 * X)).filter (sparse k)
    let B := Finset.Ico X (X + Nat.sqrt X)
    have hsub : lowShifts (k/4) X ⊆ B ∪ I.biUnion (fun e => E.image (fun m => m + 2 ^ e)) := by
      intro n hn
      obtain ⟨hI, heven, hp⟩ := mem_filter.mp hn
      obtain ⟨e, heI, hrep⟩ := hp
      obtain ⟨hnlo, hnhi⟩ := mem_Ico.mp hI
      by_cases hbound : n < X + Nat.sqrt X
      · exact mem_union_left _ (mem_Ico.mpr ⟨hnlo, hbound⟩)
      have heb : 1 ≤ e ∧ e ≤ Nat.log 2 X / 2 := mem_Icc.mp heI
      have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show e * 2 ≤ Nat.log 2 X by omega)).trans (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
      rw [pow_mul] at hpow
      have hsh : 2 ^ e ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by simpa only [sq] using hpow)
      have hev : Even (2 ^ e) := Even.pow_of_ne_zero (by decide : Even (2 : ℕ)) (by omega)
      have hle : 2 ^ e ≤ n := by omega
      apply mem_union_right
      refine mem_biUnion.mpr ⟨e, heI, mem_image.mpr ⟨n - 2 ^ e, ?_, Nat.sub_add_cancel hle⟩⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (Nat.sub_le n _).trans hnhi.le⟩,
        sparse_of_low hX (by omega) ((Nat.sub_le n _).trans hnhi.le) hk hrep
          ((Nat.even_sub hle).2 (iff_of_true heven hev))⟩
    have hu : (I.biUnion (fun e => E.image (fun m => m + 2 ^ e))).card ≤ I.card * E.card := calc
      _ ≤ ∑ e ∈ I, (E.image (fun m => m + 2 ^ e)).card := card_biUnion_le
      _ ≤ ∑ _e ∈ I, E.card := sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by simp
    have h := (card_le_card hsub).trans (card_union_le _ _)
    exact h.trans (by simpa [B, I, E] using Nat.add_le_add_left hu B.card)

  have low_sums_subset {J U : ℕ → ℂ} {S : ℕ} {a : ℝ} (ha : 0 ≤ a)
      (total : ∀ m, (J m + U m).re ≤ (G m:ℝ)*(Real.log m)^2) :
      (Icc (S/2) S).filter (sparse (a/2)) ⊆
      ((Icc (S/2) S).filter (fun n => Even n ∧ (J n).re < a*S)) ∪
        ((range (S+1)).filter (fun n => (a/2)*S ≤ ‖U n‖)) := by
    intro m hm
    obtain ⟨hw,he,low⟩ := mem_filter.mp hm
    by_cases hJ : (J m).re < a*S
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,he,hJ⟩)
    · apply mem_union_right
      have hmS := (mem_Icc.mp hw).2
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      have hb : (a/2)*(m:ℝ) ≤ (a/2)*S := mul_le_mul_of_nonneg_left (by exact_mod_cast hmS) (by linarith)
      have ht := total m
      rw [Complex.add_re] at ht
      linarith [neg_abs_le (U m).re,Complex.abs_re_le_norm (U m)]

  have log_power_budget : ∀ᶠ S : ℕ in atTop, (Real.log S)^9 * (S:ℝ)^(7/10:ℝ) ≤ (S:ℝ)^(18/25:ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (9:ℝ) (by norm_num : (0:ℝ)<1/50)).def zero_lt_one
    filter_upwards [h.natCast_atTop,eventually_ge_atTop (1:ℕ)] with S hs hS
    have pos : 0 < (S:ℝ) := by exact_mod_cast (show 0<S by omega)
    have hlog : (Real.log S)^9 ≤ (S:ℝ)^(1/50:ℝ) := by
      simpa [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg,Real.rpow_nonneg,
        Real.log_natCast_nonneg] using hs
    calc
      _ ≤ (S:ℝ)^(1/50:ℝ)*(S:ℝ)^(7/10:ℝ) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg pos.le _)
      _ = _ := by rw [←Real.rpow_add pos]; norm_num

  have shift_count_from_shell {k C : ℝ} (hk : 0<k)
      (H : ∀ᶠ X : ℕ in atTop, (((Icc X (2*X)).filter (sparse k)).card:ℝ) ≤ C*(X:ℝ)^(18/25:ℝ)) :
      ∀ᶠ X : ℕ in atTop, ((lowShifts (k/4) X).card:ℝ) ≤ (1+C)*(X:ℝ)^(3/4:ℝ) := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<3/100)).def h2
    filter_upwards [H,hb.natCast_atTop,eventually_ge_atTop (2:ℕ)] with X hx hlog htwo
    have hX : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have pos := zero_lt_one.trans_le hX
    have hlog' : Real.log (X:ℝ) ≤ Real.log 2*(X:ℝ)^(3/100:ℝ) := by
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg X),
        abs_of_nonneg (Real.rpow_nonneg pos.le _)] using hlog
    have hL : ((Nat.log 2 X / 2 : ℕ):ℝ) ≤ (X:ℝ)^(3/100:ℝ) := calc
      _ ≤ Real.log X / Real.log 2 :=
        (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (Real.natLog_le_logb X 2)
      _ ≤ _ := (div_le_iff₀ h2).mpr (by simpa only [mul_comm] using hlog')
    have hEdge : (Nat.sqrt X:ℝ) ≤ (X:ℝ)^(3/4:ℝ) := calc
      _ ≤ Real.sqrt (X:ℝ) := (Real.le_sqrt (Nat.cast_nonneg _) pos.le).mpr (by exact_mod_cast Nat.sqrt_le' X)
      _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    have hp := mul_le_mul hL hx (Nat.cast_nonneg _) (Real.rpow_nonneg pos.le _)
    have heq : (X:ℝ)^(3/100:ℝ)*(C*(X:ℝ)^(18/25:ℝ)) = C*(X:ℝ)^(3/4:ℝ) := by
      rw [mul_left_comm,←Real.rpow_add pos]; norm_num
    rw [heq] at hp
    have hcard : ((lowShifts (k/4) X).card:ℝ) ≤ (Nat.sqrt X:ℝ) + ((Nat.log 2 X / 2:ℕ):ℝ) *
      (((Icc X (2*X)).filter (sparse k)).card:ℝ) := by exact_mod_cast low_shift_card hk htwo
    linarith only [hcard,hp,hEdge]

  have shifted_richness_of_arc_bounds
      (major minor : ℕ → ℕ → ℕ → ℕ → ℂ)
      (total : ∀ S Y P m, (major S Y P m + minor S Y P m).re ≤ (G m:ℝ)*(Real.log m)^2)
      (hMajor : ∃ a K : ℝ, 0<a ∧ 0<K ∧ ∀ᶠ S : ℕ in atTop, ∃ Y<S, ∃ P : ℕ,
        (S:ℝ)^(3/10:ℝ) ≤ P ∧ (P:ℝ) ≤ (S:ℝ)^(2/5:ℝ) ∧
          (((Icc (S/2) S).filter (fun n => Even n ∧ (major S Y P n).re < a*S)).card:ℝ)
            ≤ K*(S:ℝ)^(18/25:ℝ))
      (hMinor : ∀ a : ℝ, 0<a → ∃ D : ℝ, 0<D ∧ ∀ᶠ S : ℕ in atTop, ∀ Y<S, ∀ P : ℕ,
        (S:ℝ)^(3/10:ℝ) ≤ P → P ≤ S → ∀ M : ℕ,
          (((range M).filter (fun n => a*S ≤ ‖minor S Y P n‖)).card:ℝ)
            ≤ D*(Real.log S)^9*(S:ℝ)^(7/10:ℝ)) :
      ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ T : ℕ, ∀ X≥T,
        ((lowShifts c X).card:ℝ) ≤ C*(X:ℝ)^(3/4:ℝ) := by
    obtain ⟨a,K,ha,hK,hJ⟩ := hMajor
    obtain ⟨D,hD,hU⟩ := hMinor (a/2) (by positivity)
    let C := (K+D)*(2:ℝ)^(18/25:ℝ)
    have hC : 0<C := by dsimp [C]; positivity
    suffices hs : ∀ᶠ X : ℕ in atTop, (((Icc X (2*X)).filter (sparse (a/2))).card:ℝ)
        ≤ C*(X:ℝ)^(18/25:ℝ) from
      ⟨a/2/4,1+C,by positivity,by positivity,eventually_atTop.mp (shift_count_from_shell (by positivity) hs)⟩
    have hscale : Tendsto (fun X : ℕ => 2*X) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop b] with X hX using (by omega)
    filter_upwards [hscale.eventually hJ,hscale.eventually hU,hscale.eventually log_power_budget,eventually_ge_atTop (1:ℕ)] with X hj hu budget hX
    let S := 2*X
    obtain ⟨Y,hy,P,hp,hps,height⟩ := hj
    have hscaleOne : (1:ℝ) ≤ S := by exact_mod_cast (show 1≤S by dsimp [S]; omega)
    have hCap : P ≤ S := by
      exact_mod_cast hps.trans ((Real.rpow_le_rpow_of_exponent_le hscaleOne (by norm_num : (2/5:ℝ)≤1)).trans_eq (Real.rpow_one _))
    have minorBound := hu Y hy P hp hCap (S+1)
    have comb := (card_le_card (low_sums_subset (S:=S) ha.le (total S Y P))).trans (card_union_le _ _)
    have count : (((Icc (S/2) S).filter (sparse (a/2))).card:ℝ) ≤
        (((Icc (S/2) S).filter (fun n => Even n ∧ (major S Y P n).re < a*S)).card:ℝ) +
        (((range (S+1)).filter (fun n => a/2*S ≤ ‖minor S Y P n‖)).card:ℝ) := by exact_mod_cast comb
    have hB : D*(Real.log S)^9*(S:ℝ)^(7/10:ℝ) ≤ D*(S:ℝ)^(18/25:ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left budget hD.le
    have sh : S/2=X := by dsimp [S]; omega
    have combined := count.trans (add_le_add height (minorBound.trans hB))
    rw [sh] at combined
    calc
      _ ≤ (K+D)*(S:ℝ)^(18/25:ℝ) := by simpa only [add_mul] using combined
      _ = _ := by dsimp [S,C]; rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring

  let weight := fun (Y k : ℕ) => if Y<k then (if Nat.Prime k then Real.log k else 0) else 0
  let f := fun (S Y m : ℕ) (t : ℝ) =>
    (∑ k ∈ Finset.range (S+1), ((weight Y k : ℝ):ℂ)*wave ((k:ℝ)*t))^2 * wave (-(m:ℝ)*t)
  let arcs := fun (S P : ℕ) => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤P ∧ a≤q ∧ Nat.Coprime a q ∧
      |t-(a:ℝ)/q| ≤ (P:ℝ)/((q:ℝ)*S)}
  let J := fun (S Y P m : ℕ) => intervalIntegral ((arcs S P).indicator (f S Y m)) 0 1 MeasureTheory.volume
  let U := fun (S Y P m : ℕ) => intervalIntegral ((arcs S P)ᶜ.indicator (f S Y m)) 0 1 MeasureTheory.volume

  have measurable_block_arcs (Q n : ℕ) :
      MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((q : ℝ) * (n : ℝ))} := by
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro a
    by_cases h : 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hmeas : MeasurableSet {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (q * n)} :=
        measurableSet_le (show Continuous (fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|) by fun_prop).measurable
          measurable_const
      convert hmeas using 1
      ext t
      exact ⟨fun h => h.2.2.2.2, fun h => ⟨h₁, h₂, h₃, h₄, h⟩⟩
    · convert MeasurableSet.empty (α := ℝ) using 1
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h₁, h₂, h₃, h₄, _⟩
      exact h ⟨h₁, h₂, h₃, h₄⟩

  have indicator_integral_split {f : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
      {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
      intervalIntegral (s.indicator f) a b volume +
        intervalIntegral (sᶜ.indicator f) a b volume = intervalIntegral f a b volume := by
    have hi {u : Set ℝ} (hu : MeasurableSet u) :
        IntervalIntegrable (u.indicator f) volume a b :=
      ⟨hf.1.indicator hu, hf.2.indicator hu⟩
    rw [← intervalIntegral.integral_add (hi hs) (hi hs.compl)]
    apply congrArg (fun g : ℝ → ℂ => intervalIntegral g a b volume)
    funext t
    by_cases ht : t ∈ s <;> simp [ht]

  have splitArc (X Y P m : ℕ) : J X Y P m + U X Y P m = ∫ t in (0:ℝ)..1, f X Y m t := by
    apply indicator_integral_split (measurable_block_arcs P X)
    have cont : Continuous (f X Y m) := by dsimp [f,wave]; fun_prop
    exact cont.intervalIntegrable _ _

  have wide_full_le_rep (X Y P m : ℕ) :
      (J X Y P m + U X Y P m).re ≤ (G m:ℝ)*(Real.log m)^2 := by
    rw [splitArc]
    refine coefficient_le_count (weight Y) m X ?_ ?_ ?_
    · intro k
      by_cases h : Y<k <;> by_cases hp : k.Prime <;>
        simp [weight,h,hp,Real.log_natCast_nonneg]
    · intro k hk
      by_cases h : Y<k <;> by_cases hp : k.Prime
      · simpa [weight,h,hp] using
          Real.log_le_log (show (0:ℝ) < k by exact_mod_cast hp.pos) (show (k:ℝ) ≤ m by exact_mod_cast hk)
      all_goals simp [weight,h,hp,Real.log_natCast_nonneg]
    · intro k hk
      simp [weight,hk]

  exact shifted_richness_of_arc_bounds J U wide_full_le_rep hJ hU
