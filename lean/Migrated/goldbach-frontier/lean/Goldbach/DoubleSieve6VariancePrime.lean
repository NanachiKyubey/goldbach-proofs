import Goldbach.DoubleSieve6ProfilesPrime
import Goldbach.DoubleSieve6VarianceBoxes
import Goldbach.DoubleSieve6VarianceTransfer
import Goldbach.DoubleSieve5VarianceAuxRamp
import Batteries.Tactic.OpenPrivate

/-! The centered, ramped degree-one whole factor. -/

namespace Goldbach.DS6

open Finset MeasureTheory DSBox DS5Profile DS5Variance
open scoped Classical

noncomputable section

open private primeDensity primeAverage from Goldbach.DoubleSieve6ProfilesPrime

def primeBox (t : ℝ) (X : ℕ) : List (ℝ × ℝ) :=
  [(max 2 (sr2Z (Y X) t : ℝ), (Y X : ℝ))]

/-- On either ramp, the profile is the exact continuous unit increment of
the rough prime box. -/
theorem primeProfile_eq_box (s : Slot) {X n : ℕ} {t : ℝ} (hX : 16 ≤ X)
    (hBox : max 2 (sr2Z (Y X) t : ℝ) ≤ x X / 16) :
    primeProfile s X n = (Real.log (x X) * commonCutoff s X n) *
      (cont (primeBox t X) n - cont (primeBox t X) (↑(n - 1 : ℕ))) := by
  by_cases hn : commonCutoff s X n = 0
  · simp [primeProfile, hn]
  let a := max 2 (sr2Z (Y X) t : ℝ)
  let b : ℝ := Y X
  let ℓ := Real.log (x X)
  let A := Real.log a / ℓ
  let B := Real.log b / ℓ
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hx₁₆ : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hℓ : 0 < ℓ := Real.log_pos hx
  have ha : 1 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨hnlo, hnhi⟩ := support_bounds s (cutoff_support s (by omega) hn)
  have hnb : (n : ℝ) ≤ b := Nat.cast_le.mpr (hnhi.trans (by unfold Y; omega))
  have hnA : x X / 16 < (n : ℝ) - 1 := by linarith
  have hn₀ : 1 ≤ n := by
    have h := (cutoff_window_support s (by omega : 0 < X) hn).1
    omega
  have hab : a ≤ b := hBox.trans (hnA.le.trans (by linarith))
  have hB : A ≤ B := div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hab) hℓ.le
  have hA : 0 < A := div_pos (Real.log_pos ha) hℓ
  have hPow (u : ℝ) (hu : 0 < u) : x X ^ (Real.log u / ℓ) = u := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hx), mul_comm]
    change Real.exp (Real.log u / ℓ * ℓ) = u
    rw [div_mul_cancel₀ _ hℓ.ne', Real.exp_log hu]
  have hList : physicalBox (x X) [(A, B)] = primeBox t X := by
    change [(x X ^ (Real.log a / ℓ), x X ^ (Real.log b / ℓ))] = [(a, b)]
    rw [hPow a (by linarith), hPow b (by linarith)]
  have hCo := box_coarea hx hA (l := [(A, B)]) (by simp)
    (fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨le_rfl, hB, le_rfl⟩)
    (v₁ := (n : ℝ) - 1) (v₂ := (n : ℝ)) (by linarith) (by linarith)
  rw [hList] at hCo
  have hInt :
      (∫ v in ((n : ℝ) - 1)..n, sliceDensity [(A, B)] (Real.log v / ℓ)) = primeAverage X n := by
    unfold primeAverage
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by linarith : (n : ℝ) - 1 ≤ n)] at hv
    have hvL : a < v := hBox.trans_lt (hnA.trans_le hv.1)
    have hvH : v ≤ b := hv.2.trans hnb
    have hvA : A < Real.log v / ℓ := div_lt_div_of_pos_right (Real.log_lt_log (by linarith) hvL) hℓ
    have hvB : Real.log v / ℓ ≤ B :=
      div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hvH) hℓ.le
    simp only [sliceDensity, exponentKernel, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hvA, hvB⟩),
      one_div_div, primeDensity, max_eq_right (hnA.le.trans hv.1)]
    rfl
  rw [hInt] at hCo
  rw [primeProfile, Nat.cast_sub hn₀, Nat.cast_one, ← hCo]
  ring

private theorem atom_single_prefix {d : ℕ} (χ : DirichletCharacter ℂ d) (a b : ℝ) (n : ℕ) :
    atom χ [(a, b)] n = ∑ p ∈ (primesIn a b).filter (· ≤ n), χ (p : ZMod d) := by
  simp only [atom_cons, atom_nil, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr ((mem_primesIn.mp hp).1.pos)
  have he : 1 ≤ (n : ℝ) / p ↔ p ≤ n := by
    rw [le_div_iff₀ hp₀, one_mul, Nat.cast_le]
  simp [he, mul_ite]

private theorem atom_single_increment {d n : ℕ} (χ : DirichletCharacter ℂ d) (a b : ℝ)
    (hn : 1 ≤ n) :
    atom χ [(a, b)] n - atom χ [(a, b)] (↑(n - 1 : ℕ)) =
      if n ∈ primesIn a b then χ (n : ZMod d) else 0 := by
  simp only [atom_single_prefix, sum_filter, ← sum_sub_distrib]
  have hstep (p : ℕ) : (if p ≤ n then χ (p : ZMod d) else 0) -
      (if p ≤ n - 1 then χ (p : ZMod d) else 0) = (if p = n then χ (p : ZMod d) else 0) := by
    by_cases hp : p = n
    · subst p
      simp [show ¬n ≤ n - 1 by omega]
    · by_cases hpn : p ≤ n
      · have hp' : p ≤ n - 1 := by omega
        simp [hpn, hp', hp]
      · have hp' : ¬p ≤ n - 1 := by omega
        simp [hpn, hp', hp]
  simp_rw [hstep]
  simp

private theorem prime_box_discrepancy {d X n : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (s : Slot) {t : ℝ} (hX : 16 ≤ X) (hBox : max 2 (sr2Z (Y X) t : ℝ) ≤ x X / 16) :
    ((primeWeight s t X n : ℂ) * χ (n : ZMod d) -
      if χ = 1 then (primeProfile s X n : ℂ) else 0) =
      ((Real.log (x X) * commonCutoff s X n : ℝ) : ℂ) *
        (Wbox χ (primeBox t X) n - Wbox χ (primeBox t X) (↑(n - 1 : ℕ))) := by
  by_cases hn : commonCutoff s X n = 0
  · simp [primeWeight, primeProfile, hn]
  have hX₀ : 0 < X := by omega
  have hs := cutoff_support s hX₀ hn
  obtain ⟨hlo, hhi⟩ := support_bounds s hs
  have hn₀ : 1 ≤ n := by
    have := (cutoff_window_support s hX₀ hn).1
    omega
  have hz : max 2 (sr2Z (Y X) t : ℝ) < (n : ℝ) := hBox.trans_lt (by
    linarith [show (0 : ℝ) ≤ x X from Nat.cast_nonneg X])
  have hR : sr2Z (Y X) t ≤ n := Nat.cast_le.mp (((le_max_right 2 _).trans_lt hz).le)
  have hnb : (n : ℝ) ≤ (Y X : ℝ) := Nat.cast_le.mpr (hhi.trans (by unfold Y; omega))
  simp only [primeWeight, sharpPrime, hs, hR, and_true, true_and, Wbox, sub_sub_sub_comm,
    primeProfile_eq_box s hX hBox]
  change _ =
    _ * ((atom χ [(max 2 (sr2Z (Y X) t : ℝ), (Y X : ℝ))] n -
      atom χ [(max 2 (sr2Z (Y X) t : ℝ), (Y X : ℝ))] (↑(n - 1 : ℕ))) -
      ((if χ = 1 then (cont (primeBox t X) n : ℂ) else 0) -
        if χ = 1 then (cont (primeBox t X) (↑(n - 1 : ℕ)) : ℂ) else 0))
  rw [atom_single_increment _ _ _ hn₀]
  simp only [mem_primesIn, hz, hnb, and_true]
  by_cases hp : n.Prime <;> by_cases hc : χ = 1 <;>
    simp [hp, hc] <;> ring_nf <;> simp

private theorem sum_increments {A : Type*} [AddCommGroup A] (f : ℕ → A) {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ j ∈ Ioc lo hi, (f j - f (j - 1)) = f hi - f lo := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ hi h ih => rw [sum_Ioc_succ_top h, ih]; simp

theorem prime_characterWindows (H : DirichletLZerosOnLine) (s : Slot)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    CharacterWindows (primeWeight s t) (primeProfile s) t := by
  obtain ⟨C, K, hC, hWin⟩ := prime_window_intervals H (t := t)
  obtain ⟨X₀, _, hCut⟩ := cutoff_below_slot ht ht₁
  refine ⟨(2 + 2 * 524288 ^ 2) * C, K, by positivity, max 16 X₀, by omega, ?_⟩
  intro X hX d h _ hd hh hhX χ
  have h16 : 16 ≤ X := (le_max_left ..).trans hX
  have hBox := hCut X ((le_max_right ..).trans hX)
  let a := max 2 (sr2Z (Y X) t : ℝ)
  let b : ℝ := Y X
  let f (n : ℕ) := Wbox χ (primeBox t X) n
  let α (n : ℕ) := f n - f (n - 1)
  let ν : ℝ := if χ = 1 then x X / (x X ^ t) else 0
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hν : 0 ≤ ν := by dsimp [ν]; split_ifs <;> positivity
  have hA : max 2 (x X ^ t) ≤ a := by
    have hXY : x X ≤ x (Y X) := Nat.cast_le.mpr (by unfold Y; omega)
    exact max_le_max le_rfl ((Real.rpow_le_rpow hx.le hXY ht.le).trans (Nat.le_ceil _))
  have hb : b = 2 * x X := by simp [b, Y, x]
  have hab : a ≤ b := hBox.trans (by rw [hb]; linarith)
  have hb2 : b ≤ x X ^ 2 := by
    rw [hb]
    have hX₂ : (2 : ℝ) ≤ x X := by unfold x; exact_mod_cast (show 2 ≤ X by omega)
    nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hX₂)]
  have hwin (m : ℕ) (hm : 1 ≤ m) (hmh : m ≤ h) :
      (∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2) ≤
        C * L X ^ K * (x X * m + ν * (m : ℝ) ^ 2) := by
    have he : (∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2) =
        Var χ [(a, b)] (Icc (X / 8) (3 * X)) m := by
      unfold Var
      refine sum_congr rfl fun u _ => ?_
      rw [show (∑ n ∈ Ioc u (u + m), α n) = f (u + m) - f u from sum_increments f (by omega)]
      simp [f, primeBox, a, b]
    rw [he]
    refine (hWin X d m χ a b h16 hd hm (hmh.trans hhX) hA hab hb2).trans_eq ?_
    dsimp [ν]
    split_ifs <;> ring
  have hScaled := ramp_character_window h16 hh hhX (commonCutoff s X) α
    (fun n => (abs_of_nonneg (cutoff_nonneg s X n)).trans_le (cutoff_le_one s X n))
    (fun n => (cutoff_succ_bound s (by omega) n).trans
      (div_le_div_of_nonneg_right (by norm_num) hx.le))
    (fun n hn => by
      obtain ⟨hl, hu⟩ := cutoff_window_support s (by omega : 0 < X) hn
      exact ⟨hl, hu.trans (by unfold Y; omega)⟩) hC.le hν hwin
  simp_rw [prime_box_discrepancy χ s h16 hBox]
  change _ ≤ (2 + 2 * 524288 ^ 2) * C * L X ^ (K + 2) *
    (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / x X ^ t else 0))
  refine hScaled.trans_eq ?_
  dsimp [ν]
  split_ifs <;> ring

theorem primeWeight_atom_bound (s : Slot) (t : ℝ) {X : ℕ} (hX : 1 ≤ X) (n : ℕ) :
    |primeWeight s t X n| ≤ L X := by
  unfold primeWeight sharpPrime
  split_ifs
  · have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg _
    rw [abs_mul, abs_of_nonneg (cutoff_nonneg s X n), abs_of_nonneg hlog]
    exact (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (cutoff_le_one s X n)).trans
      (SieveRangeGap.log_X_le_L hX)
  · rw [mul_zero, abs_zero]
    exact zero_le_one.trans (PowerSavingGap.one_le_L X)

theorem prime_stepVariance (H : DirichletLZerosOnLine) (s : Slot) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    StepVariance (DS5Plan.step (primeWeight s t) (primeProfile s)) t := by
  refine stepVariance_of_common_windows (B := 1) (by norm_num) ht₁.le
    (prime_characterWindows H s ht ht₁) (primeProfile_regular s) ⟨3, le_rfl, fun X hX => ⟨?_, ?_, ?_⟩⟩
  · exact fun n => by simpa using primeWeight_atom_bound s t (by omega : 1 ≤ X) n
  · intro n hn
    have hn' : n ∈ s.support X ∧ n.Prime ∧ sr2Z (Y X) t ≤ n := by
      by_contra h
      exact hn (by simp [primeWeight, sharpPrime, h])
    refine ⟨hn'.2.1.pos, (support_bounds s hn'.1).2.trans (by unfold Y; omega), fun q hq hqn => ?_⟩
    rcases (Nat.dvd_prime hn'.2.1).mp hqn with h | rfl
    · have := hq.two_le
      omega
    · have hXY : x X ≤ x (Y X) := Nat.cast_le.mpr (by unfold Y; omega)
      exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hXY ht.le).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn'.2.2))
  · intro n hn
    have hz : commonCutoff s X n = 0 := by
      by_contra h
      obtain ⟨hl, hh⟩ := cutoff_window_support s (by omega : 0 < X) h
      exact hn (mem_Icc.mpr ⟨by omega, hh.trans (by unfold Y; omega)⟩)
    simp [primeProfile, hz]

/-- The actual DS6 prime factor supplies the four whole-factor fields. -/
theorem prime_wholeOK (H : DirichletLZerosOnLine) (p : RangeParams) (s : Slot)
    {t : ℝ} (ht : 1 / 8 ≤ t) (ht₁ : t < 1) (b : Branch)
    (hW : b.whole = primeWeight s t) (hρ : b.profile = primeProfile s) :
    WholeOK (b.wholeTransform p.primeSide) b.stepTransform p := by
  refine branch_wholeOK_of_stepVariance b p (B := 1) (by norm_num) ht ?_ ?_ ?_
  · refine ⟨3, le_rfl, fun X hX n _ => ?_⟩
    simpa [hW] using primeWeight_atom_bound s t (by omega : 1 ≤ X) n
  · rw [hρ]
    exact primeProfile_regular s
  · simpa only [Branch.stepTransform, hW, hρ] using
      prime_stepVariance H s ((by norm_num : (0 : ℝ) < 1 / 8).trans_le ht) ht₁

end

end Goldbach.DS6
