import Mathlib
import Conjectures.Goldbach.Type2MovingDiagonalMoment

/-
The moving mixed spectrum follows Qmhou's Goldbach proofs PR 4211
and its Apache-2.0 references, including Type2MovingDiagonalMoment.
The cited dyadic and sampling estimates are used at the square-root scale.
https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4211
-/

section

namespace B13ArithmeticShortWindowCover

open Finset

/-- Sample count for the half-width equal to the integral ceiling of the square root. -/
def sqrtSamples (n : ℕ) : ℕ := Nat.sqrt (n - 1) + 2

theorem sqrtSamples_half_width (n : ℕ) (hn : 0 < n) :
    n ≤ (sqrtSamples n - 1) ^ 2 ∧ sqrtSamples n - 1 ≤ n := by
  have hroot := Nat.lt_succ_sqrt' (n - 1)
  have hlo : n - 1 + 1 = n := by omega
  have hhi := Nat.sqrt_le_self (n - 1)
  have hw : sqrtSamples n - 1 = (n - 1).sqrt.succ := by unfold sqrtSamples; omega
  rw [hw]
  omega

private theorem sqrtSamples_mono {n m : ℕ} (h : n ≤ m) : sqrtSamples n ≤ sqrtSamples m :=
  Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.sub_le_sub_right h 1)) 2

/-- A moment bound at the integer square-root scale extends to all larger half-widths at cost three. -/
theorem extend_moment (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (δ C : ℝ)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (T : ℕ)
    (base : ∀ x : ℕ, T ≤ x → 0 < x → Even x →
      (∑ j ∈ range (sqrtSamples x), a (x + 2*j)) ≤ C * (sqrtSamples x : ℝ) * (x : ℝ)^(-δ)) :
    ∀ n H : ℕ, T ≤ n → 0 < n → Even n → n ≤ H^2 → H ≤ n →
      (∑ j ∈ range (H+1), a (n + 2*j)) ≤ (3*C) * ((H : ℝ)+1) * (n : ℝ)^(-δ) := by
  intro n H hT hn he hsqrt hH
  let upper := sqrtSamples (3*n)
  let rate : ℝ := C * (n : ℝ)^(-δ)
  have rate_nonneg : 0 ≤ rate := by unfold rate; positivity
  have upper_le : upper ≤ 2*(H+1) := by
    have hsq : 3*n-1 ≤ (2*H)^2 := by
      calc
        3*n-1 ≤ 3*n := Nat.sub_le ..
        _ ≤ 3*H^2 := Nat.mul_le_mul_left _ hsqrt
        _ ≤ (2*H)^2 := by nlinarith only [Nat.zero_le (H^2)]
    have hroot := Nat.sqrt_le_sqrt hsq
    rw [Nat.sqrt_eq'] at hroot
    unfold upper sqrtSamples
    omega
  have tile (r : ℕ) : ∀ k : ℕ, k+r ≤ H+1 →
      (∑ j ∈ range r, a (n+2*(k+j))) ≤ ((r : ℝ)+(upper : ℝ))*rate := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro k hkr
      by_cases hr : r = 0
      · simp [hr, mul_nonneg (Nat.cast_nonneg upper) rate_nonneg]
      have hk : k ≤ H := by omega
      let x := n+2*k
      let len := sqrtSamples x
      have hx : n ≤ x := by unfold x; omega
      have hx' : x ≤ 3*n := by unfold x; omega
      have hex : Even x := he.add ⟨k, by ring⟩
      have hlen : 0 < len := by unfold len sqrtSamples; omega
      have hupper : len ≤ upper := sqrtSamples_mono hx'
      have hlocal : (∑ j ∈ range len, a (n+2*(k+j))) ≤ (len : ℝ)*rate := by
        have hbase := base x (hT.trans hx) (hn.trans_le hx) hex
        have hmono : (x : ℝ)^(-δ) ≤ (n : ℝ)^(-δ) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by exact_mod_cast hx) (neg_nonpos.mpr hδ)
        calc
          _ = ∑ j ∈ range len, a (x+2*j) := by
            apply sum_congr rfl
            intro j _
            congr 1
            unfold x
            omega
          _ ≤ C*(len : ℝ)*(x : ℝ)^(-δ) := hbase
          _ ≤ C*(len : ℝ)*(n : ℝ)^(-δ) := mul_le_mul_of_nonneg_left hmono (by positivity)
          _ = (len : ℝ)*rate := by unfold rate; ring
      by_cases hsmall : r ≤ len
      · have hp : (∑ j ∈ range r, a (n+2*(k+j))) ≤ ∑ j ∈ range len, a (n+2*(k+j)) :=
          sum_le_sum_of_subset_of_nonneg (range_mono hsmall) (fun j _ _ => ha _)
        have hc : (len : ℝ) ≤ (r : ℝ)+(upper : ℝ) := by
          exact_mod_cast hupper.trans (Nat.le_add_left upper r)
        exact hp.trans (hlocal.trans (mul_le_mul_of_nonneg_right hc rate_nonneg))
      · let rest := r-len
        have hrlen : len+rest = r := by unfold rest; omega
        have hrest : rest < r := by unfold rest; omega
        have hfit : k+len+rest ≤ H+1 := by omega
        have htail := ih rest hrest (k+len) hfit
        have htail' : (∑ j ∈ range rest, a (n+2*(k+(len+j)))) ≤
            ((rest : ℝ)+(upper : ℝ))*rate := by
          simpa only [Nat.add_assoc] using htail
        conv_lhs => rw [← hrlen, sum_range_add]
        have hs : ((len : ℝ)+(rest : ℝ)) = (r : ℝ) := by exact_mod_cast hrlen
        calc
          _ ≤ (len : ℝ)*rate + ((rest : ℝ)+(upper : ℝ))*rate := add_le_add hlocal htail'
          _ = (((len : ℝ)+(rest : ℝ))+(upper : ℝ))*rate := by ring
          _ = ((r : ℝ)+(upper : ℝ))*rate := by rw [hs]
  have hcover := tile (H+1) 0 (by simp)
  simp only [zero_add] at hcover
  have upper_le' : (upper : ℝ) ≤ 2*((H : ℝ)+1) := by exact_mod_cast upper_le
  calc
    _ ≤ (((H+1 : ℕ) : ℝ)+(upper : ℝ))*rate := hcover
    _ ≤ (3*((H : ℝ)+1))*rate := by
      apply mul_le_mul_of_nonneg_right _ rate_nonneg
      push_cast
      linarith only [upper_le']
    _ = (3*C) * ((H : ℝ)+1) * (n : ℝ)^(-δ) := by unfold rate; ring

/-- The uniform even-step mean bound is equivalent to its integer square-root specialization. -/
theorem window_estimate_iff (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n H : ℕ, T ≤ n → Even n → n ≤ H^2 → H ≤ n →
      (∑ j ∈ range (H+1), a (n+2*j)) / ((H+1 : ℕ) : ℝ) ≤ C * (n : ℝ)^(-δ)) ↔
    (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n : ℕ, T ≤ n → Even n →
      (∑ j ∈ range (sqrtSamples n), a (n+2*j)) / (sqrtSamples n : ℝ) ≤ C * (n : ℝ)^(-δ)) := by
  constructor
  · rintro ⟨C,hC,T,h⟩
    refine ⟨C,hC,max T 1,?_⟩
    intro n hn he
    have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right T 1).trans hn)
    obtain ⟨hsqrt,hupper⟩ := sqrtSamples_half_width n hn'
    have hsamp : sqrtSamples n - 1 + 1 = sqrtSamples n := by unfold sqrtSamples; omega
    simpa only [hsamp] using h n (sqrtSamples n-1) ((le_max_left T 1).trans hn) he hsqrt hupper
  · rintro ⟨C,hC,T,h⟩
    refine ⟨3*C,by positivity,max T 1,?_⟩
    have base (x : ℕ) (hx : max T 1 ≤ x) (_ : 0 < x) (he : Even x) :
        (∑ j ∈ range (sqrtSamples x), a (x+2*j)) ≤ C * (sqrtSamples x : ℝ) * (x : ℝ)^(-δ) := by
      have hpos : 0 < (sqrtSamples x : ℝ) := by unfold sqrtSamples; positivity
      have hsum := (div_le_iff₀ hpos).mp (h x ((le_max_left T 1).trans hx) he)
      simpa only [mul_right_comm] using hsum
    intro n H hn he hsqrt hupper
    have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right T 1).trans hn)
    have hsum := extend_moment a ha δ C hδ hC.le (max T 1) base n H hn hn' he hsqrt hupper
    apply (div_le_iff₀ (by positivity : 0 < ((H+1 : ℕ) : ℝ))).mpr
    push_cast
    simpa only [mul_right_comm] using hsum

end B13ArithmeticShortWindowCover

end

section

namespace B13ShortFreeze

open Finset GoldbachTransitionSquare TypeTwoDiagonal MeasureTheory

noncomputable section

theorem rpow_inc_le {x y r : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hr : r ≤ 1) :
    y ^ r - x ^ r ≤ (y - x) * x ^ (r - 1) := by
  have hq : 1 ≤ y / x := (one_le_div hx).2 hxy
  have hp := Real.rpow_le_rpow_of_exponent_le hq hr
  rw [Real.rpow_one] at hp
  have hfac : y ^ r = x ^ r * (y / x) ^ r := by
    rw [← Real.mul_rpow hx.le (zero_le_one.trans hq), mul_div_cancel₀ _ hx.ne']
  calc
    _ ≤ x ^ r * (y / x - 1) := by
      rw [hfac]
      linarith only [mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx.le r)]
    _ = (y - x) * (x ^ r / x) := by field_simp
    _ = _ := by
      have h : x ^ r / x = x ^ (r - 1) := by rw [Real.rpow_sub hx, Real.rpow_one]
      rw [h]

theorem short_rpow_inc {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (hs : (m : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ)) {r : ℝ} (hr : r ≤ 1) :
    (m : ℝ) ^ r - (n : ℝ) ^ r ≤ 4 * (n : ℝ) ^ (r - 1 / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ((m : ℝ) - n) * (n : ℝ) ^ (r - 1) :=
      rpow_inc_le hn' (by exact_mod_cast hnm) hr
    _ ≤ (4 * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (r - 1) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hn']; congr 2; ring

theorem short_floor_inc {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (hs : (m : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ)) {r : ℝ} (hr : r ≤ 1) :
    (⌊(m : ℝ) ^ r⌋₊ : ℝ) - (⌊(n : ℝ) ^ r⌋₊ : ℝ) ≤
      4 * (n : ℝ) ^ (r - 1 / 2) + 1 := by
  have hm := Nat.floor_le (show 0 ≤ (m : ℝ) ^ r by positivity)
  have hfloor := Nat.lt_floor_add_one ((n : ℝ) ^ r)
  linarith only [hm, hfloor, short_rpow_inc hn hnm hs hr]

theorem small_cutoff_inc {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (hs : (m : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ)) {r : ℝ} (hr : r ≤ 1 / 2) :
    ⌊(m : ℝ) ^ r⌋₊ ≤ ⌊(n : ℝ) ^ r⌋₊ + 5 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : r - 1 / 2 ≤ 0 := by linarith
  have hi := Real.rpow_le_rpow_of_exponent_le hn' hr'
  rw [Real.rpow_zero] at hi
  have hfloor := short_floor_inc hn hnm hs (by linarith : r ≤ 1)
  have h : (⌊(m : ℝ) ^ r⌋₊ : ℝ) ≤ (⌊(n : ℝ) ^ r⌋₊ : ℝ) + 5 := by linarith
  exact_mod_cast h

theorem short_log_inc {n m : ℕ} (hm : m ≤ 5 * n) :
    Nat.log 2 (m + 2) ≤ Nat.log 2 (n + 2) + 3 := by
  have h : m + 2 ≤ (n + 2) * 2 * 2 * 2 := by omega
  refine (Nat.log_mono_right (b := 2) h).trans_eq ?_
  rw [Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) (by omega),
    Nat.log_mul_base (by decide) (by omega)]

theorem short_to_five {n m : ℕ} (hn : 0 < n)
    (hs : (m : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ)) : m ≤ 5 * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hi := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [Real.rpow_one] at hi
  have h : (m : ℝ) ≤ 5 * n := by linarith
  exact_mod_cast h

theorem deep_mono_of_cutoffs {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (hB : cutoffB n = cutoffB m) (hL : Nat.log 2 (n + 2) = Nat.log 2 (m + 2)) :
    deep n ⊆ deep m := by
  apply Set.compl_subset_compl.mpr
  unfold wide
  intro x hx
  obtain ⟨q, a, hq, hqB, ha, hcop, hx⟩ := hx
  use q, a, hq, hB ▸ hqB, ha, hcop
  rw [hB, hL]
  refine hx.trans ?_
  apply div_le_div_of_nonneg_left (by positivity)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    exact mul_pos hq' hn'
  · gcongr

def label (n : ℕ) : ℕ :=
  cutoffU n + cutoffL n + cutoffB n + Nat.log 2 (n + 2)

theorem cutoff_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (fun n : ℕ => ⌊(n : ℝ) ^ r⌋₊) :=
  fun _ _ h => Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) hr)

theorem label_mono : Monotone label := by
  intro n m h
  unfold label
  have hU : cutoffU n ≤ cutoffU m := cutoff_mono (by norm_num) h
  have hL : cutoffL n ≤ cutoffL m := cutoff_mono (by norm_num) h
  have hB : cutoffB n ≤ cutoffB m := cutoff_mono (by norm_num) h
  have hlog := Nat.log_mono_right (b := 2) (Nat.add_le_add_right h 2)
  omega

theorem label_inc {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (hs : (m : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ)) :
    label m ≤ label n + 18 := by
  unfold label
  have hU : cutoffU m ≤ cutoffU n + 5 := small_cutoff_inc hn hnm hs (by norm_num)
  have hL : cutoffL m ≤ cutoffL n + 5 := small_cutoff_inc hn hnm hs (by norm_num)
  have hB : cutoffB m ≤ cutoffB n + 5 := small_cutoff_inc hn hnm hs (by norm_num)
  have hlog := short_log_inc (short_to_five hn hs)
  omega

theorem cutoffs_of_label {n m : ℕ} (hnm : n ≤ m) (h : label n = label m) :
    cutoffU n = cutoffU m ∧ cutoffL n = cutoffL m ∧ cutoffB n = cutoffB m ∧
      Nat.log 2 (n + 2) = Nat.log 2 (m + 2) := by
  have hU : cutoffU n ≤ cutoffU m := cutoff_mono (by norm_num) hnm
  have hL : cutoffL n ≤ cutoffL m := cutoff_mono (by norm_num) hnm
  have hB : cutoffB n ≤ cutoffB m := cutoff_mono (by norm_num) hnm
  have hlog := Nat.log_mono_right (b := 2) (Nat.add_le_add_right hnm 2)
  unfold label at h
  omega

private theorem crossed_count_general (N l u : ℕ) :
    (crossedMultiples N l u).card ≤ (max l u - min l u) * (N / (min l u + 1)) := calc
  _ ≤ ∑ d ∈ Ioc (min l u) (max l u), ((Ioc 0 N).filter (fun m => d ∣ m)).card :=
    card_biUnion_le
  _ ≤ ∑ _ ∈ Ioc (min l u) (max l u), N / (min l u + 1) := by
    apply sum_le_sum
    intro d hd
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    exact Nat.div_le_div_left (mem_Ioc.mp hd).1 (by omega)
  _ = _ := by simp

def topCutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊

theorem top_crossed_count {n m N : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hN : N ≤ 5 * n)
    (hs : (m : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ)) :
    ((crossedMultiples N (topCutoff n) (topCutoff m)).card : ℝ) ≤
      25 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hmono : topCutoff n ≤ topCutoff m := cutoff_mono (by norm_num) hnm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hi := short_floor_inc hn hnm hs (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have he : (2 / 3 : ℝ) - 1 / 2 = 1 / 6 := by norm_num
  rw [he] at hi
  have hi' : ((topCutoff m - topCutoff n : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ (1 / 6 : ℝ) := by
    rw [Nat.cast_sub hmono]
    change (⌊(m : ℝ) ^ (2 / 3 : ℝ)⌋₊ : ℝ) - (⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ : ℝ) ≤ _
    linarith only [hi, Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  have hfloor : (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((topCutoff n + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hd' : ((N / (topCutoff n + 1) : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hnat := Nat.div_mul_le_self N (topCutoff n + 1)
    have hreal : ((N / (topCutoff n + 1) : ℕ) : ℝ) * ((topCutoff n + 1 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast hnat
    have h := (mul_le_mul_of_nonneg_left hfloor
      (Nat.cast_nonneg (N / (topCutoff n + 1)))).trans hreal
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hn' _)).2 at h
    have hN' : (N : ℝ) ≤ 5 * n := by exact_mod_cast hN
    refine h.trans ((div_le_div_of_nonneg_right hN' (by positivity)).trans_eq ?_)
    rw [mul_div_assoc]
    congr 1
    have hs' : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
    rw [← hs', Real.rpow_sub hn', Real.rpow_one]
  have hb := crossed_count_general N (topCutoff n) (topCutoff m)
  rw [min_eq_left hmono, max_eq_right hmono] at hb
  calc
    _ ≤ ((topCutoff m - topCutoff n : ℕ) : ℝ) *
        ((N / (topCutoff n + 1) : ℕ) : ℝ) := by exact_mod_cast hb
    _ ≤ (5 * (n : ℝ) ^ (1 / 6 : ℝ)) * (5 * (n : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul hi' hd' (Nat.cast_nonneg _) (by positivity)
    _ = 25 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        _ = 25 * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hn']; norm_num

def bandParams (third : Bool) (n : ℕ) : BandParams :=
  if third then ⟨n, cutoffU n, cutoffB n, topCutoff n, cutoffU n⟩
  else ⟨n, cutoffU n, cutoffU n, cutoffL n, cutoffU n⟩

theorem band_changes_short (third : Bool) {n m N : ℕ}
    (hn : 0 < n) (hnm : n ≤ m) (hN : N ≤ 5 * n)
    (hs : (m : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ)) (hl : label n = label m) :
    ((changes N (bandParams third n) (bandParams third m)).card : ℝ) ≤
      29 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨hU, hL, hB, _⟩ := cutoffs_of_label hnm hl
  have hS : (((Ioc n m).card : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hnm]
    exact hs
  have he (q : ℕ) : crossedMultiples N q q = ∅ := by simp [crossedMultiples]
  cases third
  · simp only [bandParams, Bool.false_eq_true, ite_false, changes, min_eq_left hnm,
      max_eq_right hnm, hU, hL, he, union_empty]
    linarith only [hS, show 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) by positivity]
  · simp only [bandParams, ite_true, changes, min_eq_left hnm, max_eq_right hnm,
      hU, hB, he, union_empty]
    have hcard : (((Ioc n m ∪ crossedMultiples N (topCutoff n) (topCutoff m)).card : ℕ) : ℝ) ≤
        ((Ioc n m).card : ℝ) + ((crossedMultiples N (topCutoff n) (topCutoff m)).card : ℝ) := by
      exact_mod_cast card_union_le (Ioc n m) (crossedMultiples N (topCutoff n) (topCutoff m))
    linarith only [hcard, hS, top_crossed_count hn hnm hN hs]

theorem width_le_short {n H : ℕ} (hn : 0 < n) (hH : H ≤ (n - 1).sqrt + 1) :
    (2 * H : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hsq : (n - 1).sqrt ^ 2 ≤ n := (Nat.sqrt_le' _).trans (Nat.sub_le _ _)
  have h : (((n - 1).sqrt : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)
  have hH' : (H : ℝ) ≤ ((n - 1).sqrt : ℕ) + 1 := by exact_mod_cast hH
  have h1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  rw [Real.sqrt_eq_rpow] at h h1
  linarith

theorem frozen_diff_energy {N : ℕ} (u v : ℕ → ℝ) (S : Finset ℕ) {W : ℝ}
    (hu : ∀ m ≤ N, |u m| ≤ W) (hv : ∀ m ≤ N, |v m| ≤ W)
    (hS : ∀ m ≤ N, m ∉ S → u m = v m) :
    mass Set.univ (fun t => fourierSum N u t - fourierSum N v t) ≤ 4 * (S.card : ℝ) * W^2 := by
  classical
  have eq : (fun t => fourierSum N u t - fourierSum N v t) =
      fourierSum N (fun m => u m - v m) := funext (fun t => (fourierSum_sub ..).symm)
  rw [eq]
  have hp : mass Set.univ (fourierSum N (fun m => u m - v m)) =
      ∑ m ∈ range (N + 1), (u m - v m)^2 := by
    simpa only [mass, Set.indicator_univ, unitMeasure, fourierSum, GoldbachTransitionSquare.phase,
      intervalIntegral.integral_of_le zero_le_one]
      using GoldbachTransitionFourier.continuous_parseval N (fun m => u m - v m)
  rw [hp]
  have hstep (m : ℕ) (hm : m ∈ range (N + 1)) :
      (u m - v m)^2 ≤ if m ∈ S then 4 * W^2 else 0 := by
    have hmN : m ≤ N := Nat.le_of_lt_succ (mem_range.mp hm)
    split_ifs with hmS
    · have h := (abs_sub _ _).trans (add_le_add (hu m hmN) (hv m hmN))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      linarith only [hsq]
    · simp [hS m hmN hmS]
  have hc : ((range (N + 1)).filter (fun m => m ∈ S)).card ≤ S.card :=
    card_le_card fun m hm => (mem_filter.mp hm).2
  have hsum := sum_le_sum hstep
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hsum
  have hc' : (((range (N + 1)).filter (fun m => m ∈ S)).card : ℝ) ≤ S.card := by exact_mod_cast hc
  exact hsum.trans ((mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 4 * W^2)).trans_eq (by ring))

def bandTerm (P : BandParams) (m : ℕ) : ℝ :=
  if m ≤ P.top then band P.mob P.lo P.hi ArithmeticFunction.vonMangoldt m else 0

theorem bandTerm_eq_off_changes {N m : ℕ} (P Q : BandParams) (hmN : m ≤ N)
    (hout : m ∉ changes N P Q) : bandTerm P m = bandTerm Q m := by
  classical
  by_cases h0 : m = 0
  · subst m
    simp [bandTerm, band]
  have hm : m ∈ Ioc 0 N := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h0, hmN⟩
  simp only [changes, mem_union, not_or] at hout
  obtain ⟨⟨⟨⟨ht, hU⟩, hL⟩, hB⟩, _⟩ := hout
  have htop : m ≤ P.top ↔ m ≤ Q.top := by
    simp only [mem_Ioc] at ht
    omega
  unfold bandTerm
  rw [if_congr htop rfl rfl]
  by_cases hq : m ≤ Q.top
  · simp only [ite_eq_left hq, band]
    have membership (a : ℕ) (ha : a ∈ m.divisors) :
        (P.lo < a ∧ a ≤ P.hi ∧ P.mob < m / a) ↔ (Q.lo < a ∧ a ≤ Q.hi ∧ Q.mob < m / a) := by
      have hdiv := Nat.dvd_of_mem_divisors ha
      have hlo := same_side hm hL hdiv
      have hhi := same_side hm hB hdiv
      have hmob := same_side hm hU (Nat.div_dvd_of_dvd hdiv)
      omega
    rw [filter_congr membership]
    apply sum_congr rfl
    intro a ha
    have hdiv := Nat.dvd_of_mem_divisors (mem_filter.mp ha).1
    have hweights : lowMoebiusWeight P.mob a = lowMoebiusWeight Q.mob a := by
      unfold lowMoebiusWeight
      congr 1
      apply filter_congr
      intro d hd
      have h := same_side hm hU ((Nat.dvd_of_mem_divisors hd).trans hdiv)
      omega
    rw [hweights]
  · simp [hq]

def frozenSpectrum (N : ℕ) (third : Bool) (n : ℕ) : ℝ → ℂ :=
  fourierSum N (bandTerm (bandParams third n))

theorem frozen_short_mass (third : Bool) {n m N : ℕ}
    (hn : 0 < n) (hnm : n ≤ m) (hN : N ≤ 5 * n)
    (hs : (m : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ)) (hl : label n = label m)
    {W : ℝ} (hnW : ∀ j ≤ N, |bandTerm (bandParams third n) j| ≤ W)
    (hmW : ∀ j ≤ N, |bandTerm (bandParams third m) j| ≤ W) :
    mass Set.univ (fun t => frozenSpectrum N third m t - frozenSpectrum N third n t) ≤
      116 * (n : ℝ) ^ (1 / 2 : ℝ) * W^2 := by
  let S := changes N (bandParams third n) (bandParams third m)
  have henergy := frozen_diff_energy (bandTerm (bandParams third n)) (bandTerm (bandParams third m))
    S hnW hmW (fun j hj hout => bandTerm_eq_off_changes _ _ hj hout)
  have heq (t : ℝ) : ‖frozenSpectrum N third m t - frozenSpectrum N third n t‖ =
      ‖frozenSpectrum N third n t - frozenSpectrum N third m t‖ := norm_sub_rev _ _
  unfold mass at henergy ⊢
  simp only [Set.indicator_univ, heq] at henergy ⊢
  apply henergy.trans
  have hcard := band_changes_short third hn hnm hN hs hl
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard
    (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg W)
  linarith only [H]

theorem frozenSpectrum_eq {n N : ℕ} (hn : n ≤ N) (third : Bool) :
    frozenSpectrum N third n =
      fourierSum n (band (cutoffU n) (if third then cutoffB n else cutoffU n)
        (if third then topCutoff n else cutoffL n) ArithmeticFunction.vonMangoldt) := by
  funext t
  unfold frozenSpectrum fourierSum
  rw [← sum_subset (s₁ := range (n + 1)) (s₂ := range (N + 1)) (range_mono (Nat.succ_le_succ hn)) (by
    intro m hm ho
    have h : ¬m ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using ho
    cases third <;> simp [bandTerm, bandParams, h])]
  apply sum_congr rfl
  intro m hm
  have h := Nat.le_of_lt_succ (mem_range.mp hm)
  cases third <;> simp [bandTerm, bandParams, h]

theorem coefficient_product_budget (A : Set ℝ) (hA : MeasurableSet A)
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (k : ℕ)
    {s : ℝ} (hs : 0 < s) :
    ‖coefficient A (fun t => f t * g t) k‖ ≤
      (1 / 2) * (s * mass Set.univ f + s⁻¹ * mass Set.univ g) := by
  have hphase : Continuous (TypeTwoDiagonal.phase k) := by unfold TypeTwoDiagonal.phase; fun_prop
  let e : ℝ → ℂ := fun t => g t * TypeTwoDiagonal.phase k t
  have he : Continuous e := hg.mul hphase
  have hnorm (t : ℝ) : ‖e t‖ = ‖g t‖ := by
    have hph : ‖TypeTwoDiagonal.phase k t‖ = 1 := GoldbachTransitionSquare.norm_phase _
    simp only [e, norm_mul, hph, mul_one]
  have h := GoldbachTransitionFourier.norm_indicator_product_le
    hs hA hf.measurable he.measurable
    ((hf.norm.pow 2).intervalIntegrable 0 1) ((he.norm.pow 2).intervalIntegrable 0 1)
  simpa only [coefficient, mass, Set.indicator_univ, unitMeasure, hnorm, e,
    mul_assoc, intervalIntegral.integral_of_le zero_le_one] using h

theorem coefficient_product_freeze_budget (A : Set ℝ) (hA : MeasurableSet A)
    (x y u v : ℝ → ℂ) (hx : Continuous x) (hy : Continuous y)
    (hu : Continuous u) (hv : Continuous v) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ‖coefficient A (fun t => x t * y t) k - coefficient A (fun t => u t * v t) k‖ ≤
      (1 / 2) * (s * (mass Set.univ (fun t => x t - u t) + mass Set.univ (fun t => y t - v t))
        + s⁻¹ * (mass Set.univ y + mass Set.univ u)) := by
  have hphase : Continuous (TypeTwoDiagonal.phase k) := by unfold TypeTwoDiagonal.phase; fun_prop
  have integrable {f : ℝ → ℂ} (hf : Continuous f) :
      Integrable (A.indicator (fun t => f t * TypeTwoDiagonal.phase k t)) unitMeasure :=
    (continuous_unit_integrable (hf.mul hphase)).indicator hA
  have eq : coefficient A (fun t => x t * y t) k - coefficient A (fun t => u t * v t) k =
      coefficient A (fun t => (x t - u t) * y t) k +
        coefficient A (fun t => (y t - v t) * u t) k := by
    unfold coefficient
    rw [← integral_sub (integrable (f := fun t => x t * y t) (hx.mul hy))
      (integrable (f := fun t => u t * v t) (hu.mul hv)),
      ← integral_add (integrable (f := fun t => (x t - u t) * y t) ((hx.sub hu).mul hy))
      (integrable (f := fun t => (y t - v t) * u t) ((hy.sub hv).mul hu))]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ A
    · simp only [Set.indicator_of_mem ht]; ring
    · simp [Set.indicator_of_notMem ht]
  rw [eq]
  apply (norm_add_le _ _).trans
  exact (add_le_add
    (coefficient_product_budget A hA (fun t => x t - u t) y (hx.sub hu) hy k hs)
    (coefficient_product_budget A hA (fun t => y t - v t) u (hy.sub hv) hu k hs)).trans_eq (by ring)

theorem frozenSpectrum_energy (N : ℕ) (third : Bool) (n : ℕ) {W : ℝ}
    (hw : ∀ j ≤ N, |bandTerm (bandParams third n) j| ≤ W) :
    mass Set.univ (frozenSpectrum N third n) ≤ ((N : ℝ) + 1) * W^2 := by
  have hP := GoldbachTransitionFourier.continuous_parseval N (bandTerm (bandParams third n))
  simp only [mass, Set.indicator_univ, unitMeasure, fourierSum, GoldbachTransitionSquare.phase,
    intervalIntegral.integral_of_le zero_le_one, frozenSpectrum] at hP ⊢
  rw [hP]
  calc
    _ ≤ ∑ _m ∈ range (N + 1), W^2 := sum_le_sum fun m hm => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (hw m (Nat.le_of_lt_succ (mem_range.mp hm))) 2
    _ = _ := by simp

theorem frozenSpectrum_continuous (N : ℕ) (third : Bool) (n : ℕ) :
    Continuous (frozenSpectrum N third n) := continuous_fourierSum _ _

theorem window_labels_card {n H : ℕ} (hn : 0 < n) (hH : H ≤ (n - 1).sqrt + 1) :
    ((range (H + 1)).image (fun j => label (n + 2 * j))).card ≤ 19 := by
  have hsub : (range (H + 1)).image (fun j => label (n + 2 * j)) ⊆
      Icc (label n) (label n + 18) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    have hjH : j ≤ H := Nat.le_of_lt_succ (mem_range.mp hj)
    have hs : ((n + 2 * j : ℕ) : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      push_cast
      have hj' : (j : ℝ) ≤ H := by exact_mod_cast hjH
      linarith only [width_le_short hn hH, hj']
    exact mem_Icc.mpr ⟨label_mono (by omega), label_inc hn (by omega) hs⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  omega

theorem window_fiber_interval (n H a : ℕ)
    (hS : ((range (H + 1)).filter (fun j => label (n + 2 * j) = a)).Nonempty) :
    ∃ lo hi : ℕ, lo ≤ hi ∧ hi ≤ H ∧
      (range (H + 1)).filter (fun j => label (n + 2 * j) = a) = Icc lo hi := by
  let S := (range (H + 1)).filter (fun j => label (n + 2 * j) = a)
  let lo := S.min' hS
  let hi := S.max' hS
  have hlo : lo ∈ S := min'_mem _ _
  have hhi : hi ∈ S := max'_mem _ _
  have hiH : hi ≤ H := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hhi).1)
  refine ⟨lo, hi, min'_le _ _ hhi, hiH, ?_⟩
  change S = Icc lo hi
  ext j
  constructor
  · intro hj
    exact mem_Icc.mpr ⟨min'_le _ _ hj, le_max' _ _ hj⟩
  · intro hj
    obtain ⟨hlo', hhi'⟩ := mem_Icc.mp hj
    have hlabel_lo := (mem_filter.mp hlo).2
    have hlabel_hi := (mem_filter.mp hhi).2
    have h1 : label (n + 2 * lo) ≤ label (n + 2 * j) := label_mono (by omega)
    have h2 : label (n + 2 * j) ≤ label (n + 2 * hi) := label_mono (by omega)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩

theorem frozen_coefficient_error {n m N : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (hN : N ≤ 5 * n) (hs : (m : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ))
    (hl : label n = label m) {W : ℝ}
    (hnW : ∀ third j, j ≤ N → |bandTerm (bandParams third n) j| ≤ W)
    (hmW : ∀ third j, j ≤ N → |bandTerm (bandParams third m) j| ≤ W)
    (A : Set ℝ) (hA : MeasurableSet A) (k : ℕ) :
    ‖coefficient A (fun t => frozenSpectrum N false m t * frozenSpectrum N true m t) k -
      coefficient A (fun t => frozenSpectrum N false n t * frozenSpectrum N true n t) k‖ ≤
        122 * (n : ℝ) ^ (3 / 4 : ℝ) * W^2 := by
  let s := (n : ℝ) ^ (1 / 4 : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : 0 < s := Real.rpow_pos_of_pos hn' _
  refine (coefficient_product_freeze_budget A hA _ _ _ _
    (frozenSpectrum_continuous N false m) (frozenSpectrum_continuous N true m)
    (frozenSpectrum_continuous N false n) (frozenSpectrum_continuous N true n) k hs').trans ?_
  have h1 := frozen_short_mass false hn hnm hN hs hl (hnW false) (hmW false)
  have h2 := frozen_short_mass true hn hnm hN hs hl (hnW true) (hmW true)
  have h3 := frozenSpectrum_energy N true m (hmW true)
  have h4 := frozenSpectrum_energy N false n (hnW false)
  have hN' : (N : ℝ) + 1 ≤ 6 * n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := (show (N : ℝ) ≤ 5 * n by exact_mod_cast hN)
    linarith
  have hmultiply := mul_le_mul_of_nonneg_right hN' (sq_nonneg W)
  have a := add_le_add h1 h2
  have b := add_le_add (h3.trans hmultiply) (h4.trans hmultiply)
  have hmain := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left a hs'.le)
    (mul_le_mul_of_nonneg_left b (inv_nonneg.mpr hs'.le))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hmain.trans_eq ?_
  have ha : s * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [s]
    rw [← Real.rpow_add hn']
    norm_num
  have hb : s⁻¹ * (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [s]
    rw [← Real.rpow_neg hn'.le]
    calc
      _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn']; norm_num
  calc
    _ = (116 * (s * (n : ℝ) ^ (1 / 2 : ℝ)) + 6 * (s⁻¹ * (n : ℝ))) * W^2 := by ring
    _ = _ := by rw [ha, hb]; ring

-- The divisor envelope and coefficient estimate adapt Qmhou's bounds in Goldbach proofs PR 4211.
theorem bandTerm_bound : ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 0 < N →
    ∀ P : BandParams, ∀ m ≤ N, |bandTerm P m| ≤ D * (N : ℝ) ^ (1 / 1024 : ℝ) := by
  obtain ⟨C, hC, envelope⟩ := fine_divisor_envelope
  have hCp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨3072 * C^2, by positivity, ?_⟩
  intro N hN P m hm
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold bandTerm
  split_ifs
  · have H := band_uniform_bound N P.mob P.lo P.hi m hm hN (envelope N)
      (fun b => (le_of_eq (abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := b)))))
    have hlog : Real.log (N:ℝ) ≤ 3072 * (N : ℝ) ^ (1 / 3072 : ℝ) :=
      (Real.log_le_rpow_div (x := (N : ℝ)) (Nat.cast_nonneg N)
        (by norm_num : (0 : ℝ) < 1 / 3072)).trans_eq (by ring)
    refine H.trans ((mul_le_mul_of_nonneg_left hlog (sq_nonneg _)).trans_eq ?_)
    calc
      _ = 3072 * C^2 * (((N : ℝ) ^ (1 / 3072 : ℝ)) ^ (3 : ℕ)) := by ring
      _ = _ := by rw [← Real.rpow_mul_natCast hN'.le]; norm_num
  · rw [abs_zero]
    positivity

def frozenCoefficient (N n k : ℕ) : ℂ :=
  coefficient (deep k) (fun t => frozenSpectrum N false n t * frozenSpectrum N true n t) k

def actualCoefficient (n : ℕ) : ℂ := frozenCoefficient n n n

theorem padded_actual_coefficient {m N : ℕ} (hm : m ≤ N) :
    frozenCoefficient N m m = actualCoefficient m := by
  simp only [actualCoefficient, frozenCoefficient, frozenSpectrum_eq hm,
    frozenSpectrum_eq (le_refl m)]

theorem frozen_at_sample : ∃ C : ℝ, 0 < C ∧ ∀ n H : ℕ, 0 < n → H ≤ (n - 1).sqrt + 1 →
    ∀ i j : ℕ, i ≤ j → j ≤ H → label (n + 2 * i) = label (n + 2 * j) →
      ‖actualCoefficient (n + 2 * j) -
        frozenCoefficient (n + 2 * H) (n + 2 * i) (n + 2 * j)‖ ≤
        C * (n : ℝ) ^ (385 / 512 : ℝ) := by
  obtain ⟨D, hD, weight⟩ := bandTerm_bound
  refine ⟨(122 * D^2) * 5, by positivity, ?_⟩
  intro n H hn hH i j hij hj hlabel
  let N := n + 2 * H
  let a := n + 2 * i
  let b := n + 2 * j
  have ha : n ≤ a := by dsimp [a]; omega
  have ha' : 0 < a := hn.trans_le ha
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hb : b ≤ N := by dsimp [b, N]; omega
  have hN : 0 < N := ha'.trans_le (hab.trans hb)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNs : (N : ℝ) - n ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [N]
    push_cast
    linarith only [width_le_short hn hH]
  have hN5 : N ≤ 5 * n := short_to_five hn hNs
  have hNa : N ≤ 5 * a := hN5.trans (Nat.mul_le_mul_left 5 ha)
  have hr : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (a : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hnr.le (by exact_mod_cast ha) (by norm_num)
  have habs : (b : ℝ) - a ≤ 4 * (a : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (n : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (b : ℝ) ≤ N := by exact_mod_cast hb
    linarith only [h1, h2, hr, hNs]
  have hdeep : MeasurableSet (deep b) := (wide_measurable _ _ _).compl
  rw [← padded_actual_coefficient hb]
  unfold frozenCoefficient
  have hw := frozen_coefficient_error ha' hab hNa habs hlabel
    (fun third => weight N hN (bandParams third a))
    (fun third => weight N hN (bandParams third b)) (deep b) hdeep b
  have hpow : (a : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab.trans hb) (by norm_num)
  refine hw.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 122)) (sq_nonneg _)).trans ?_)
  have hN5' : (N : ℝ) ≤ 5 * n := by exact_mod_cast hN5
  have htarget := Real.rpow_le_rpow hNr.le hN5' (by norm_num : (0 : ℝ) ≤ 385 / 512)
  have hfive : (5 : ℝ) ^ (385 / 512 : ℝ) ≤ 5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (385 / 512 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  calc
    _ = (122 * D^2) * ((N : ℝ) ^ (3 / 4 : ℝ) * ((N : ℝ) ^ (1 / 1024 : ℝ)) ^ (2 : ℕ)) := by ring
    _ = (122 * D^2) * (N : ℝ) ^ (385 / 512 : ℝ) := by
      rw [← Real.rpow_mul_natCast hNr.le, ← Real.rpow_add hNr]
      norm_num
    _ ≤ (122 * D^2) * (5 * n : ℝ) ^ (385 / 512 : ℝ) :=
      mul_le_mul_of_nonneg_left htarget (by positivity)
    _ = (122 * D^2) * ((5 : ℝ) ^ (385 / 512 : ℝ) * (n : ℝ) ^ (385 / 512 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hnr.le]
    _ ≤ (122 * D^2) * (5 * (n : ℝ) ^ (385 / 512 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfive (by positivity)) (by positivity)
    _ = _ := by ring

theorem actual_window_energy_of_frozen {T : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (fixed : ∀ n H lo hi : ℕ, T ≤ n → 0 < n → Even n →
      n ≤ H^2 → H ≤ (n - 1).sqrt + 1 → lo ≤ hi → hi ≤ H →
      label (n + 2 * lo) = label (n + 2 * hi) →
      (∑ j ∈ Icc lo hi,
        ‖frozenCoefficient (n + 2 * H) (n + 2 * lo) (n + 2 * j)‖^2) ≤
        A * ((H : ℝ) + 1) * (n : ℝ) ^ (1011 / 512 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n H : ℕ, T ≤ n → 0 < n → Even n →
      n ≤ H^2 → H ≤ (n - 1).sqrt + 1 →
      (∑ j ∈ range (H + 1), ‖actualCoefficient (n + 2 * j)‖^2) ≤
        C * ((H : ℝ) + 1) * (n : ℝ) ^ (1011 / 512 : ℝ) := by
  obtain ⟨B, hB, hfreeze⟩ := frozen_at_sample
  have hAB : 0 < A + B^2 := add_pos_of_nonneg_of_pos hA (sq_pos_of_pos hB)
  refine ⟨38 * (A + B^2), mul_pos (by norm_num) hAB, ?_⟩
  intro n H hT hn hnEven hroot hH
  let S := range (H + 1)
  let key (j : ℕ) := label (n + 2 * j)
  let F := S.image key
  let G (a : ℕ) := S.filter (fun j => key j = a)
  have hF : F.card ≤ 19 := window_labels_card hn hH
  have maps (j : ℕ) (hj : j ∈ S) : key j ∈ F := mem_image_of_mem _ hj
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : ((n : ℝ) ^ (385 / 512 : ℝ)) ^ (2 : ℕ) ≤ (n : ℝ) ^ (1011 / 512 : ℝ) := by
    rw [← Real.rpow_mul_natCast hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  let budget := ((H : ℝ) + 1) * (n : ℝ) ^ (1011 / 512 : ℝ)
  have budget_nonneg : 0 ≤ budget := by unfold budget; positivity
  have each (a : ℕ) (ha : a ∈ F) :
      (∑ j ∈ G a, ‖actualCoefficient (n + 2 * j)‖^2) ≤ 2 * (A + B^2) * budget := by
    obtain ⟨j, hj, ha⟩ := mem_image.mp ha
    have hnon : (G a).Nonempty := ⟨j, mem_filter.mpr ⟨hj, ha⟩⟩
    obtain ⟨lo, hi, hlo, hhi, hG⟩ := window_fiber_interval n H a hnon
    change G a = Icc lo hi at hG
    have hlabel (j : ℕ) (hj : j ∈ Icc lo hi) : key j = a := by
      have hj' : j ∈ G a := by rw [hG]; exact hj
      exact (mem_filter.mp hj').2
    have ll := hlabel lo (mem_Icc.mpr ⟨le_refl _, hlo⟩)
    have hh := hlabel hi (mem_Icc.mpr ⟨hlo, le_refl _⟩)
    let g (j : ℕ) := frozenCoefficient (n + 2 * H) (n + 2 * lo) (n + 2 * j)
    have step (j : ℕ) (hj : j ∈ Icc lo hi) : ‖actualCoefficient (n + 2 * j)‖^2 ≤
        2 * (B^2 * (n : ℝ) ^ (1011 / 512 : ℝ) + ‖g j‖^2) := by
      have lof := (mem_Icc.mp hj).1
      have hif := (mem_Icc.mp hj).2
      have H := hfreeze n H hn hH lo j lof (hif.trans hhi) (ll.trans (hlabel j hj).symm)
      have Hd := ((pow_le_pow_left₀ (norm_nonneg _) H 2).trans_eq (mul_pow ..)).trans
        (mul_le_mul_of_nonneg_left hp (sq_nonneg B))
      exact (sq_triangle _ (g j)).trans (mul_le_mul_of_nonneg_left
        (add_le_add Hd le_rfl) (by norm_num))
    have hiN : ((Icc lo hi).card : ℝ) ≤ (H : ℝ) + 1 := by
      have hc := card_le_card (show Icc lo hi ⊆ S from fun j hj =>
        mem_range.mpr (((mem_Icc.mp hj).2.trans hhi).trans_lt (Nat.lt_succ_self H)))
      simpa [S] using (show ((Icc lo hi).card : ℝ) ≤ (S.card : ℝ) by exact_mod_cast hc)
    have hfixed := fixed n H lo hi hT hn hnEven hroot hH hlo hhi (ll.trans hh.symm)
    rw [hG]
    calc
      _ ≤ ∑ j ∈ Icc lo hi, 2 * (B^2 * (n : ℝ) ^ (1011 / 512 : ℝ) + ‖g j‖^2) :=
        sum_le_sum step
      _ = 2 * (((Icc lo hi).card : ℝ) * (B^2 * (n : ℝ) ^ (1011 / 512 : ℝ)) +
          ∑ j ∈ Icc lo hi, ‖g j‖^2) := by
        rw [← Finset.mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        have hc := mul_le_mul_of_nonneg_right hiN
          (by positivity : 0 ≤ B^2 * (n : ℝ) ^ (1011 / 512 : ℝ))
        change (∑ j ∈ Icc lo hi, ‖g j‖^2) ≤ _ at hfixed
        dsimp [budget]
        nlinarith only [hc, hfixed]
  calc
    _ = ∑ a ∈ F, ∑ j ∈ G a, ‖actualCoefficient (n + 2 * j)‖^2 :=
      (sum_fiberwise_of_maps_to (s := S) (t := F) maps _).symm
    _ ≤ ∑ _a ∈ F, 2 * (A + B^2) * budget := sum_le_sum each
    _ = (F.card : ℝ) * (2 * (A + B^2) * budget) := by simp
    _ ≤ 19 * (2 * (A + B^2) * budget) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (by positivity)
    _ = _ := by dsimp [budget]; ring

theorem actualCoefficient_eq_pair (n : ℕ) :
    actualCoefficient n =
      pairIntegral (deep n) n
        (band (cutoffU n) (cutoffU n) (cutoffL n) ArithmeticFunction.vonMangoldt)
        (band (cutoffU n) (cutoffB n) (topCutoff n) ArithmeticFunction.vonMangoldt) := by
  simp only [actualCoefficient, frozenCoefficient, frozenSpectrum_eq (le_refl n),
    Bool.false_eq_true, ite_false, ite_true, pairIntegral, coefficient, unitMeasure,
    TypeTwoDiagonal.phase, GoldbachTransitionSquare.phase, intervalIntegral.integral_of_le zero_le_one]

theorem actual_window_mean_of_energy {n H : ℕ} (hn : 0 < n) {C : ℝ}
    (henergy : (∑ j ∈ range (H + 1), ‖actualCoefficient (n + 2 * j)‖^2) ≤
      C * ((H : ℝ) + 1) * (n : ℝ) ^ (1011 / 512 : ℝ)) :
    (∑ j ∈ range (H + 1),
      (‖actualCoefficient (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ))^2) / ((H + 1 : ℕ) : ℝ) ≤
      C * (n : ℝ) ^ (-(13 / 512 : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have step (j : ℕ) : (‖actualCoefficient (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ))^2 ≤
      ‖actualCoefficient (n + 2 * j)‖^2 / (n : ℝ)^2 := by
    rw [← div_pow]
    gcongr
    exact_mod_cast Nat.le_add_right n (2 * j)
  have ht := sum_le_sum (s := range (H + 1)) (fun j _ => step j)
  rw [← sum_div] at ht
  have hp : (n : ℝ)^(1011 / 512 : ℝ) / (n : ℝ)^2 = (n : ℝ)^(-(13 / 512 : ℝ)) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn']
    norm_num
  push_cast
  calc
    _ ≤ ((∑ j ∈ range (H + 1), ‖actualCoefficient (n + 2 * j)‖^2) / (n : ℝ)^2) /
        ((H : ℝ) + 1) := by push_cast at ht; gcongr
    _ ≤ (C * ((H : ℝ) + 1) * (n : ℝ)^(1011 / 512 : ℝ) / (n : ℝ)^2) /
        ((H : ℝ) + 1) := by gcongr
    _ = _ := by
      rw [mul_div_assoc, hp]
      field_simp

theorem nested_even_threshold (D : ℕ → Set ℝ) (lo hi : ℕ)
    (hD : ∀ j ∈ Icc lo hi, MeasurableSet (D j))
    (hnested : ∀ i ∈ Icc lo hi, ∀ j ∈ Icc lo hi, i ≤ j → D i ⊆ D j) :
    ∃ threshold : ℝ → ℕ, Measurable threshold ∧
      ∀ j ∈ Icc lo hi, ∀ t, threshold t ≤ 2 * j ↔ t ∈ D j := by
  classical
  let failed (t : ℝ) := (Icc lo hi).filter (fun j => t ∉ D j)
  let c (t : ℝ) := (failed t).card
  let τ (t : ℝ) := 2 * (lo + c t)
  have hc (t : ℝ) : c t = ∑ j ∈ Icc lo hi, if t ∉ D j then 1 else 0 := by
    unfold c failed
    rw [← sum_filter]
    simp
  have hcMeas : Measurable c := by
    rw [show c = (fun t : ℝ => ∑ j ∈ Icc lo hi, if t ∉ D j then 1 else 0) from funext hc]
    apply Finset.measurable_sum
    intro j hj
    exact measurable_const.ite (hD j hj).compl measurable_const
  refine ⟨τ, (measurable_of_countable (fun x : ℕ => 2 * (lo + x))).comp hcMeas, ?_⟩
  intro j hj t
  obtain ⟨hjL, hjU⟩ := mem_Icc.mp hj
  by_cases ht : t ∈ D j
  · have hs : failed t ⊆ Ico lo j := by
      intro i hi
      obtain ⟨hiI, hbad⟩ := mem_filter.mp hi
      refine mem_Ico.mpr ⟨(mem_Icc.mp hiI).1, ?_⟩
      by_contra! hji
      exact hbad (hnested j hj i hiI hji ht)
    have hcard : c t ≤ j - lo := by
      have h := card_le_card hs
      rwa [Nat.card_Ico] at h
    simp only [ht, iff_true, τ]
    omega
  · have hs : Icc lo j ⊆ failed t := by
      intro i hi'
      have hiI : i ∈ Icc lo hi := by
        obtain ⟨hiL, hiJ⟩ := Finset.mem_Icc.mp hi'
        exact Finset.mem_Icc.mpr ⟨hiL, hiJ.trans hjU⟩
      refine mem_filter.mpr ⟨hiI, ?_⟩
      exact fun ht' => ht (hnested i hiI j hj (mem_Icc.mp hi').2 ht')
    have hcard : j + 1 - lo ≤ c t := by
      have h := card_le_card hs
      rwa [Nat.card_Icc] at h
    simp only [ht, iff_false, τ, not_le]
    omega

theorem deep_label_threshold {n lo hi : ℕ} (hn : 0 < n)
    (hl : label (n + 2 * lo) = label (n + 2 * hi)) :
    ∃ threshold : ℝ → ℕ, Measurable threshold ∧
      ∀ j ∈ Icc lo hi, ∀ t, threshold t ≤ 2 * j ↔ t ∈ deep (n + 2 * j) := by
  apply nested_even_threshold
  · intro j hj
    exact (wide_measurable _ _ _).compl
  · intro i hiI j hjI hij
    have key (r : ℕ) (hr : r ∈ Icc lo hi) : label (n + 2 * lo) = label (n + 2 * r) := by
      have lower : n + 2 * lo ≤ n + 2 * r := by have := (mem_Icc.mp hr).1; omega
      have upper : n + 2 * r ≤ n + 2 * hi := by have := (mem_Icc.mp hr).2; omega
      exact le_antisymm (label_mono lower) ((label_mono upper).trans_eq hl.symm)
    have ht : n + 2 * i ≤ n + 2 * j := by omega
    obtain ⟨_, _, hB, hlog⟩ := cutoffs_of_label ht ((key i hiI).symm.trans (key j hjI))
    exact deep_mono_of_cutoffs (by omega) ht hB hlog

theorem coefficient_eq_threshold_integral {D : Set ℝ} {threshold : ℝ → ℕ}
    {n j : ℕ} (active : ∀ t, threshold t ≤ 2 * j ↔ t ∈ D) (f : ℝ → ℂ) :
    coefficient D f (n + 2 * j) =
      ∫ t, (if threshold t ≤ 2 * j then f t * TypeTwoDiagonal.phase (n + 2 * j) t else 0)
        ∂unitMeasure := by
  unfold coefficient
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ D
  · simp only [Set.indicator_of_mem ht, (active t).2 ht, ite_true]
  · have ht' : ¬threshold t ≤ 2 * j := fun h => ht ((active t).1 h)
    simp only [Set.indicator_of_notMem ht, ht', ite_false]

theorem even_sample_offsets_subset {lo hi L : ℕ} (h : 2 * hi + 1 ≤ L) :
    (Icc lo hi).image (fun j => 2 * j) ⊆ range L := by
  intro j hj
  obtain ⟨i, hiI, rfl⟩ := mem_image.mp hj
  have he := (mem_Icc.mp hiI).2
  exact mem_range.mpr (by omega)

theorem sum_even_sample_offsets {α : Type*} [AddCommMonoid α] (lo hi : ℕ) (f : ℕ → α) :
    (∑ u ∈ (Icc lo hi).image (fun j => 2 * j), f u) = ∑ j ∈ Icc lo hi, f (2 * j) := by
  apply sum_image
  intro a ha b hb hab
  change 2 * a = 2 * b at hab
  omega

theorem parameter_divisor_envelope (K : ℕ) (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
      (m.divisors.card : ℝ) ≤ C * (n : ℝ)^((K : ℝ)⁻¹) := by
  obtain ⟨C, hC, estimate⟩ := divisorPower K hK
  let p : ℝ := (K : ℝ)⁻¹
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hp : 0 < p := inv_pos.mpr hKr
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C^p, Real.one_le_rpow hC hp.le, ?_⟩
  intro n m hm
  by_cases hm0 : 0 < m
  · have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have h := (estimate m hm0).trans (mul_le_mul_of_nonneg_left hm' hC0)
    have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) K) h hp.le
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow hC0 (Nat.cast_nonneg n)] at powered
    have hKp : (K : ℝ) * p = 1 := by unfold p; exact mul_inv_cancel₀ hKr.ne'
    rw [hKp, Real.rpow_one] at powered
    exact powered
  · have hz : m = 0 := by omega
    subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity

theorem parameter_bandTerm_bound (K : ℕ) (hK : 0 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 0 < N →
      ∀ P : BandParams, ∀ m ≤ N, |bandTerm P m| ≤ D * (N : ℝ)^(3 * (K : ℝ)⁻¹) := by
  obtain ⟨C, hC, estimate⟩ := parameter_divisor_envelope K hK
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  let p : ℝ := (K : ℝ)⁻¹
  have hp : 0 < p := inv_pos.mpr hKr
  refine ⟨(K : ℝ) * C^2, mul_pos hKr (sq_pos_of_pos hC0), ?_⟩
  intro N hN P m hm
  unfold bandTerm
  split_ifs
  · have h := band_uniform_bound N P.mob P.lo P.hi m hm hN (estimate N)
      (fun b => le_of_eq (abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := b))))
    have hlog : Real.log (N : ℝ) ≤ (K : ℝ) * (N : ℝ)^p := by
      refine (Real.log_le_rpow_div (x := (N : ℝ)) (Nat.cast_nonneg N) hp).trans_eq ?_
      unfold p
      rw [div_inv_eq_mul, mul_comm]
    refine h.trans ((mul_le_mul_of_nonneg_left hlog (sq_nonneg _)).trans_eq ?_)
    calc
      _ = (K : ℝ) * C^2 * (((N : ℝ)^p) ^ (3 : ℕ)) := by ring
      _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]; congr 2; unfold p; ring
  · rw [abs_zero]
    positivity

theorem frozenSpectrum_energy_eta :
    ∃ E : ℝ, 0 < E ∧ ∀ n N : ℕ, 0 < n → 0 < N → N ≤ 5 * n →
      ∀ third a, mass Set.univ (frozenSpectrum N third a) ≤ E * (n : ℝ)^(1 + 1 / 10000 : ℝ) := by
  obtain ⟨D, hD, hweight⟩ := parameter_bandTerm_bound 60000 (by decide)
  have hExp : 3 * (60000 : ℝ)⁻¹ = 1 / 20000 := by norm_num
  simp only [Nat.cast_ofNat, hExp] at hweight
  refine ⟨6 * (5 * D)^2, by positivity, ?_⟩
  intro n N hn hN hrel third a
  have hNr : (N : ℝ) ≤ 5 * n := by exact_mod_cast hrel
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNadd : (N : ℝ) + 1 ≤ 6 * n := by linarith only [hNr, hnr]
  have hpower : (N : ℝ)^(1 / 20000 : ℝ) ≤ 5 * (n : ℝ)^(1 / 20000 : ℝ) := by
    have hfive : (5 : ℝ)^(1 / 20000 : ℝ) ≤ 5 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 20000 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    calc
      _ ≤ (5 * n : ℝ)^(1 / 20000 : ℝ) := Real.rpow_le_rpow hN1 hNr (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (Nat.cast_nonneg n)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hfive (by positivity)
  have hW (m : ℕ) (hm : m ≤ N) : |bandTerm (bandParams third a) m| ≤ (5 * D) * (n : ℝ)^(1 / 20000 : ℝ) :=
    (hweight N hN _ m hm).trans
      ((mul_le_mul_of_nonneg_left hpower hD.le).trans_eq (by ring))
  have h := frozenSpectrum_energy N third a hW
  refine h.trans ((mul_le_mul_of_nonneg_right hNadd (sq_nonneg _)).trans_eq ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  have h1 : (1 / 20000 : ℝ) * (2 : ℕ) = 1 / 10000 := by norm_num
  rw [h1, Real.rpow_add (show (0 : ℝ) < n by exact_mod_cast hn), Real.rpow_one]
  ring

end

end B13ShortFreeze

end

section

namespace B13RightGeometry

open Finset
noncomputable section

def singularCap (L d : ℝ) : ℝ := if d = 0 then L else min L (1/d)

def distToInt (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

def capped (L x : ℝ) : ℝ := singularCap L (distToInt x)

private theorem singular_nonneg {L d : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d) :
    0 ≤ singularCap L d := by
  unfold singularCap
  split_ifs
  · exact hL
  · exact le_min hL (by positivity)

theorem capped_nonneg {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : 0 ≤ capped L x :=
  singular_nonneg hL (le_min (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le))

private def binWeight (L s : ℝ) (i : ℕ) : ℝ := if i = 0 then L else 1/(s*i)

private theorem binWeight_nonneg {L s : ℝ} (hL : 0 ≤ L) (hs : 0 < s) (i : ℕ) :
    0 ≤ binWeight L s i := by
  unfold binWeight
  split_ifs
  · exact hL
  · positivity

private theorem singular_le_bin {L s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    singularCap L d ≤ binWeight L s ⌊d/s⌋₊ := by
  let i := ⌊d/s⌋₊
  by_cases hi : i = 0
  · change singularCap L d ≤ binWeight L s i
    rw [binWeight, ite_eq_left hi]
    unfold singularCap
    split_ifs
    · exact le_rfl
    · exact min_le_left ..
  · have hf : (i : ℝ) ≤ d/s := Nat.floor_le (by positivity)
    have hp : 0 < s * (i : ℝ) := by positivity
    have hm : s * (i : ℝ) ≤ d := by
      simpa [mul_comm] using (le_div_iff₀ hs).mp hf
    have hd' : d ≠ 0 := ne_of_gt (hp.trans_le hm)
    change singularCap L d ≤ binWeight L s i
    rw [binWeight, ite_eq_right hi, singularCap, ite_eq_right hd']
    exact (min_le_right ..).trans (one_div_le_one_div_of_le hp hm)

private theorem same_bin_close {a b s : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ⌊a/s⌋₊ = ⌊b/s⌋₊) : |a-b| < s := by
  have ha0 : (0 : ℝ) ≤ a/s := by positivity
  have hb0 : (0 : ℝ) ≤ b/s := by positivity
  have hal := Nat.floor_le ha0
  have hau := Nat.lt_floor_add_one (a/s)
  have hbl := Nat.floor_le hb0
  have hbu := Nat.lt_floor_add_one (b/s)
  rw [he] at hal hau
  apply abs_lt.mpr
  have h₁ : a / s - b/s < 1 := by linarith
  have h₂ : b / s - a/s < 1 := by linarith
  rw [← sub_div] at h₁ h₂
  have h₁' := (div_lt_iff₀ hs).mp h₁
  have h₂' := (div_lt_iff₀ hs).mp h₂
  constructor <;> linarith

private theorem bin_harmonic (L s : ℝ) (hs : 0 < s) (M : ℕ) :
    (∑ i ∈ range (M+1), binWeight L s i) ≤ L + (1 + Real.log (M : ℝ))/s := by
  have hset : range (M+1) = insert 0 (Icc 1 M) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hzero : 0 ∉ Icc 1 M := by simp
  rw [hset, sum_insert hzero]
  have ident : (∑ i ∈ Icc 1 M, binWeight L s i) = (1/s) * (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hpos : 0 < i := (mem_Icc.mp hi).1
    rw [binWeight, ite_eq_right (ne_of_gt hpos), Rat.cast_inv, Rat.cast_natCast]
    have hi' : (i : ℝ) ≠ 0 := by positivity
    field_simp
  rw [ident]
  change L + (1/s) * (harmonic M : ℝ) ≤ L + (1+Real.log (M : ℝ))/s
  rw [one_div, mul_comm s⁻¹, ← div_eq_mul_inv]
  exact add_le_add_right (div_le_div_of_nonneg_right (harmonic_le_one_add_log M) hs.le) L

private theorem sum_singular_separated (S : Finset ℕ) (f : ℕ → ℝ) {L s : ℝ}
    (hL : 0 ≤ L) (hs : 0 < s) (hf : ∀ j ∈ S, 0 ≤ f j ∧ f j ≤ 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s ≤ |f i - f j|) :
    (∑ j ∈ S, singularCap L (f j)) ≤ L + (1+Real.log (⌊1/s⌋₊ : ℝ))/s := by
  let bins (j : ℕ) := ⌊f j/s⌋₊
  have hinj : Set.InjOn bins ↑S := by
    intro i hi j hj he
    by_contra hij
    have hi' : i ∈ S := hi
    have hj' : j ∈ S := hj
    exact (not_lt_of_ge (hsep i hi' j hj' hij))
      (same_bin_close hs (hf i hi').1 (hf j hj').1 he)
  have hsub : S.image bins ⊆ range (⌊1/s⌋₊+1) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right (hf j hj).2 hs.le)
  calc
    _ ≤ ∑ j ∈ S, binWeight L s (bins j) := sum_le_sum fun j hj => singular_le_bin hs (hf j hj).1
    _ = ∑ u ∈ S.image bins, binWeight L s u := (sum_image hinj).symm
    _ ≤ ∑ u ∈ range (⌊1/s⌋₊+1), binWeight L s u :=
      sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => binWeight_nonneg hL hs u
    _ ≤ _ := bin_harmonic L s hs _

private theorem natCast_abs_sub {i j : ℕ} (hij : i ≠ j) : (1 : ℝ) ≤ |(i : ℝ)-(j : ℝ)| := by
  rcases lt_or_gt_of_ne hij with h | h
  · have hb : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hb : (j : ℝ)+1 ≤ (i : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem sum_capped_in_cell (S : Finset ℕ) (u s L : ℝ) (hL : 0 ≤ L)
    (hs : s ≠ 0) (m : ℤ) (hfloor : ∀ j ∈ S, ⌊u + j*s⌋ = m) :
    (∑ j ∈ S, capped L (u + j*s)) ≤ 2*(L + (1+Real.log (⌊1/|s|⌋₊ : ℝ))/|s|) := by
  let f (j : ℕ) := Int.fract (u+j*s)
  have hb (j : ℕ) (_ : j∈S) : 0 ≤ f j ∧ f j ≤ 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have sep (i : ℕ) (hi : i∈S) (j : ℕ) (hj : j∈S) (hne : i ≠ j) :
    |s| ≤ |f i-f j| := by
    unfold f Int.fract
    rw [hfloor i hi, hfloor j hj, show u+i*s-(m:ℝ)-(u+j*s-(m:ℝ)) = ((i:ℝ)-(j:ℝ))*s by ring]
    rw [abs_mul]
    nlinarith only [mul_le_mul_of_nonneg_right (natCast_abs_sub hne) (abs_nonneg s)]
  have hp := abs_pos.mpr hs
  have ha := sum_singular_separated S f hL hp hb sep
  have hc (j : ℕ) (hj : j ∈ S) : 0 ≤ 1-f j ∧ 1-f j ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := hb j hj
    constructor <;> linarith
  have hd (i : ℕ) (hi : i∈S) (j : ℕ) (hj : j∈S) (hn : i ≠ j) :
      |s| ≤ |(1-f i)-(1-f j)| := by
    rw [show (1-f i)-(1-f j) = -(f i-f j) by ring, abs_neg]
    exact sep i hi j hj hn
  have ha' := sum_singular_separated S (fun j => 1-f j) hL hp hc hd
  calc
    _ ≤ ∑ j ∈ S, (singularCap L (f j) + singularCap L (1-f j)) := by
      apply sum_le_sum
      intro j hj
      change singularCap L (min (f j) (1-f j)) ≤ _
      obtain ⟨h₁,_⟩ := hb j hj
      obtain ⟨h₂,_⟩ := hc j hj
      rcases le_total (f j) (1-f j) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (singular_nonneg hL h₂)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (singular_nonneg hL h₁)
    _ ≤ _ := by rw [sum_add_distrib]; linarith only [ha, ha']

/-- Bound the capped reciprocal distance summed on a single affine progression. -/
theorem sum_capped_progression (B : ℕ) (u s L : ℝ) (hL : 0 ≤ L) (hs : s ≠ 0) :
    (∑ j ∈ range (B+1), capped L (u+j*s)) ≤
      (2+(B : ℝ)*|s|)* (2*(L + (1+Real.log (⌊1/|s|⌋₊ : ℝ))/|s|)) := by
  let x (j : ℕ) : ℝ := u+j*s
  let lo : ℝ := u + min 0 ((B : ℝ)*s)
  let hi : ℝ := u + max 0 ((B : ℝ)*s)
  let cells : Finset ℤ := Icc ⌊lo⌋ ⌊hi⌋
  let batch (m : ℤ) := (range (B+1)).filter (fun j => ⌊x j⌋ = m)
  let v : ℝ := 2*(L + (1+Real.log (⌊1/|s|⌋₊ : ℝ))/|s|)
  have hv : 0 ≤ v := by
    have hlog : 0 ≤ Real.log (⌊1/|s|⌋₊ : ℝ) := by
      by_cases h : ⌊1/|s|⌋₊ = 0
      · rw [h, Nat.cast_zero, Real.log_zero]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    unfold v
    positivity
  have width : hi-lo = (B : ℝ)*|s| := by
    unfold hi lo
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h, min_eq_left (by positivity), max_eq_right (by positivity)]
      ring
    · have h' : (B : ℝ)*s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg B) h
      rw [abs_of_nonpos h, min_eq_right h', max_eq_left h']
      ring
  have floor_order : ⌊lo⌋ ≤ ⌊hi⌋ := Int.floor_mono <| by
    have hnonneg : 0 ≤ (B : ℝ)*|s| := by positivity
    linarith only [width, hnonneg]
  have hcell (j : ℕ) (hj : j∈range (B+1)) : ⌊x j⌋ ∈ cells := by
    have hj' : (j : ℝ) ≤ B := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    have jpos : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    change ⌊x j⌋ ∈ Icc ⌊lo⌋ ⌊hi⌋
    apply mem_Icc.mpr
    constructor
    · apply Int.floor_mono
      unfold lo x
      apply add_le_add_right
      rcases le_total 0 s with h | h
      · exact (min_le_left ..).trans (mul_nonneg jpos h)
      · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hj' h)
    · apply Int.floor_mono
      unfold hi x
      apply add_le_add_right
      rcases le_total 0 s with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans (le_max_right ..)
      · exact (mul_nonpos_of_nonneg_of_nonpos jpos h).trans (le_max_left ..)
  have hcc : ((cells.card : ℕ) : ℤ) = ⌊hi⌋ + 1 - ⌊lo⌋ :=
    Int.card_Icc_of_le ⌊lo⌋ ⌊hi⌋ (by omega)
  have hcc' : (cells.card : ℝ) = (⌊hi⌋ : ℤ) + 1 - (⌊lo⌋ : ℤ) := by exact_mod_cast hcc
  have count : (cells.card : ℝ) ≤ 2+(B : ℝ)*|s| := by
    rw [hcc', ← width]
    linarith only [Int.floor_le hi, Int.lt_floor_add_one lo]
  calc
    _ = ∑ m ∈ cells, ∑ j ∈ batch m, capped L (x j) :=
      (sum_fiberwise_of_maps_to hcell _).symm
    _ ≤ ∑ _m ∈ cells, v := by
      apply sum_le_sum
      intro m _
      exact sum_capped_in_cell (batch m) u s L hL hs m
        fun j hj => (mem_filter.mp hj).2
    _ = (cells.card : ℝ)*v := by simp
    _ ≤ (2+(B : ℝ)*|s|)*v := mul_le_mul_of_nonneg_right count hv

private theorem sum_range_rectangular (f : ℕ → ℝ) (Q J : ℕ) :
    (∑ b ∈ range (J*Q), f b) = ∑ j ∈ range J, ∑ r ∈ range Q, f (j*Q+r) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- Group the progression by a period whose shift is an integer plus a real step. -/
theorem sum_capped_residue_progressions (B Q : ℕ) (hQ : 0 < Q)
    (u s L : ℝ) (hL : 0 ≤ L) (hs : s ≠ 0) (m : ℤ) (hstep : (Q : ℝ)*u = m+s) :
    (∑ b ∈ range (B+1), capped L (b*u)) ≤
      (2*(Q : ℝ)+(B : ℝ)*|s|)* (2*(L + (1+Real.log (⌊1/|s|⌋₊ : ℝ))/|s|)) := by
  let J := B/Q
  let v : ℝ := 2*(L + (1+Real.log (⌊1/|s|⌋₊ : ℝ))/|s|)
  have hv : 0 ≤ v := by
    have hlog : 0 ≤ Real.log (⌊1/|s|⌋₊ : ℝ) := by
      by_cases h : ⌊1/|s|⌋₊ = 0
      · rw [h, Nat.cast_zero, Real.log_zero]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    unfold v
    positivity
  have hb : B+1 ≤ (J+1)*Q := by
    have hh := (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self (B/Q))
    exact Nat.succ_le_of_lt hh
  have frac (r j : ℕ) : Int.fract ((↑(j*Q+r) : ℝ)*u) = Int.fract (r*u+j*s) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨(j:ℤ)*m,?_⟩
    push_cast
    rw [show ((j:ℝ)*Q+r)*u = j*((Q:ℝ)*u)+r*u by ring, hstep]
    ring
  have shift (r j : ℕ) : capped L ((↑(j*Q+r) : ℝ)*u) = capped L (r*u+j*s) := by
    simp only [capped, distToInt, frac]
  have hcount : (Q : ℝ)*(J : ℝ) ≤ B := by
    exact_mod_cast (Nat.mul_comm Q J ▸ Nat.div_mul_le_self B Q)
  have product : (Q : ℝ)*(2+(J : ℝ)*|s|) ≤ 2*(Q : ℝ)+(B : ℝ)*|s| := by
    nlinarith only [mul_le_mul_of_nonneg_right hcount (abs_nonneg s)]
  calc
    _ ≤ ∑ b ∈ range ((J+1)*Q), capped L (b*u) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hb) fun b _ _ => capped_nonneg hL _
    _ = ∑ j ∈ range (J+1), ∑ r ∈ range Q, capped L ((↑(j*Q+r) : ℝ)*u) :=
      sum_range_rectangular _ _ _
    _ = ∑ r ∈ range Q, ∑ j ∈ range (J+1), capped L (r*u+j*s) := by
      simp only [shift]
      exact sum_comm
    _ ≤ ∑ _r ∈ range Q, (2+(J : ℝ)*|s|)*v := by
      exact sum_le_sum fun r _ => sum_capped_progression J (r*u) s L hL hs
    _ = ((Q : ℝ)*(2+(J : ℝ)*|s|))*v := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right product hv

/-- The denominator itself is a valid period. Reduction by a gcd is unnecessary. -/
theorem sum_capped_low_den (B q k : ℕ) (hq : 0 < q) (hk : 0 < k)
    (p : ℤ) (β L : ℝ) (hβ : β ≠ 0) (hL : 0 ≤ L) :
    let step := (q : ℝ)*k*|β|
    (∑ b ∈ range (B+1), capped L ((b : ℝ)*((k : ℝ)*((p : ℝ)/q+β)))) ≤
      (2*(q : ℝ)+(B : ℝ)*step) * (2*(L+(1+Real.log (⌊1/step⌋₊ : ℝ))/step)) := by
  intro step
  have hqr : (q : ℝ) ≠ 0 := by positivity
  have hkr : (k : ℝ) ≠ 0 := by positivity
  have habs : |(q : ℝ)*k*β| = step := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ q by positivity),
      abs_of_nonneg (show (0:ℝ) ≤ k by positivity)]
  rw [← habs]
  apply sum_capped_residue_progressions B q hq _ ((q : ℝ)*k*β) L hL
    (mul_ne_zero (mul_ne_zero hqr hkr) hβ) ((k : ℤ)*p)
  push_cast
  field_simp

private theorem sin_abs_fract (x : ℝ) : |Real.sin (Real.pi*x)| = |Real.sin (Real.pi*Int.fract x)| := by
  have eq : Real.pi*x = Real.pi*Int.fract x+(⌊x⌋ : ℤ)*Real.pi := by
    unfold Int.fract
    ring
  rw [eq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow]
  norm_num

private theorem two_dist_le_sin_abs (x : ℝ) : 2*distToInt x ≤ |Real.sin (Real.pi*x)| := by
  have hd0 : 0 ≤ distToInt x :=
    le_min (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)
  have hd1 : distToInt x ≤ 1/2 := by
    have h₁ := min_le_left (Int.fract x) (1-Int.fract x)
    have h₂ := min_le_right (Int.fract x) (1-Int.fract x)
    unfold distToInt
    linarith
  have hsin : Real.sin (Real.pi*distToInt x) = Real.sin (Real.pi*Int.fract x) := by
    unfold distToInt
    rcases le_total (Int.fract x) (1-Int.fract x) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, show Real.pi*(1-Int.fract x) = Real.pi-Real.pi*Int.fract x by ring]
      exact Real.sin_pi_sub _
  have h := Real.mul_le_sin (x := Real.pi*distToInt x)
    (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hd1 Real.pi_pos.le])
  calc
    _ = 2/Real.pi*(Real.pi*distToInt x) := by field_simp
    _ ≤ Real.sin (Real.pi*distToInt x) := h
    _ = Real.sin (Real.pi*Int.fract x) := hsin
    _ ≤ |Real.sin (Real.pi*Int.fract x)| := le_abs_self _
    _ = _ := (sin_abs_fract x).symm

/-- The Fourier phase has period one. -/
def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

def wave (u l r : ℕ) (x : ℝ) : ℂ := ∑ j ∈ Ioc l r, phase ((u*j:ℕ)*x)

private theorem norm_phase_eq_one (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

/- The geometric-series calculation follows the exposition in
Conjectures.Goldbach.B13BilateralVaughanReduction, which credits its Apache-2.0 sources. -/
private theorem norm_wave_sin (u l r : ℕ) (x : ℝ) (hs : Real.sin (Real.pi*(u*x)) ≠ 0) :
    ‖wave u l r x‖ ≤ 1/|Real.sin (Real.pi*(u*x))| := by
  let z := Complex.exp (Complex.I*((2*Real.pi*((u:ℝ)*x):ℝ):ℂ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have chord : ‖z-1‖ = 2*|Real.sin (Real.pi*(u*x))| := by
    unfold z
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      show 2*Real.pi*((u:ℝ)*x)/2 = Real.pi*(u*x) by ring, abs_mul]
    norm_num
  have hne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at chord
    exact hs (abs_eq_zero.mp (by linarith))
  have eq : wave u l r x = z^(l+1) * ∑ j ∈ range (r-l), z^j := by
    have hset : Ioc l r = Ico (l+1) (r+1) := by
      ext j
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [wave, hset, sum_Ico_eq_sum_range, Nat.add_sub_add_right, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← pow_add]
    dsimp [z,phase]
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [eq, norm_mul, norm_pow, hz, one_pow, one_mul, geom_sum_eq hne, norm_div]
  calc
    _ ≤ 2/‖z-1‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ ‖z^(r-l)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by norm_num [norm_pow, hz]
    _ = _ := by
      rw [chord]
      have h := abs_ne_zero.mpr hs
      field_simp

theorem norm_wave_le_capped (u l r : ℕ) (x : ℝ) {L : ℝ} (hL : ((r-l : ℕ) : ℝ) ≤ L) :
    ‖wave u l r x‖ ≤ capped L (u*x) := by
  have trivial : ‖wave u l r x‖ ≤ ((r-l : ℕ) : ℝ) := by
    unfold wave
    calc
      _ ≤ ∑ j ∈ Ioc l r, ‖phase ((u*j:ℕ)*x)‖ := norm_sum_le _ _
      _ = _ := by simp [norm_phase_eq_one, Nat.card_Ioc]
  let d := distToInt ((u:ℝ)*x)
  change ‖wave u l r x‖ ≤ singularCap L d
  by_cases h : d = 0
  · rw [singularCap, ite_eq_left h]
    exact trivial.trans hL
  · have h0 : 0 < d := lt_of_le_of_ne
      (le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)) (Ne.symm h)
    have hs := two_dist_le_sin_abs ((u:ℝ)*x)
    have hd : d ≤ |Real.sin (Real.pi*(u*x))| := by
      change 2*d ≤ _ at hs
      linarith
    have hn : Real.sin (Real.pi*(u*x)) ≠ 0 :=
      abs_ne_zero.mp (ne_of_gt (h0.trans_le hd))
    rw [singularCap, ite_eq_right h]
    exact le_min (trivial.trans hL)
      ((norm_wave_sin u l r x hn).trans (one_div_le_one_div_of_le h0 hd))

theorem sum_wave_low_den (B q k : ℕ) (hq : 0 < q) (hk : 0 < k)
    (p : ℤ) (β L : ℝ) (hβ : β ≠ 0) (hL : 0 ≤ L) (lo hi : ℕ → ℕ)
    (hcap : ∀ b ∈ range (B+1), ((hi b-lo b : ℕ) : ℝ) ≤ L) :
    let step := (q : ℝ)*k*|β|
    (∑ b ∈ range (B+1), ‖wave (k*b) (lo b) (hi b) ((p : ℝ)/q+β)‖) ≤
      (2*(q : ℝ)+(B : ℝ)*step) * (2*(L+(1+Real.log (⌊1/step⌋₊ : ℝ))/step)) := by
  intro step
  apply le_trans _ (sum_capped_low_den B q k hq hk p β L hβ hL)
  apply sum_le_sum
  intro b hb
  have idx : ((↑(k*b) : ℝ)*((p : ℝ)/q+β)) = (b : ℝ)*((k : ℝ)*((p : ℝ)/q+β)) := by
    push_cast
    ring
  have h := norm_wave_le_capped (k*b) (lo b) (hi b) ((p : ℝ)/q+β) (hcap b hb)
  rwa [idx] at h

private theorem real_harmonic_le (M : ℕ) :
    (∑ i ∈ Icc 1 M, 1/(i : ℝ)) ≤ 1+Real.log (M : ℝ) := by
  have eq : (harmonic M : ℝ) = ∑ i ∈ Icc 1 M, 1/(i : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    apply sum_congr rfl
    intro i hi
    simp [one_div]
  rw [← eq]
  exact harmonic_le_one_add_log M

/-- The four contributions after expanding the residue-progression estimate. -/
theorem sum_right_waves (n B U q : ℕ) (hn : 0 < n) (hU : U ≤ n) (hq : 0 < q)
    (p : ℤ) (β D A : ℝ) (hβ : β ≠ 0) (hD : 0 ≤ D)
    (hscale : 1 ≤ (n : ℝ)*q*|β|)
    (hqd : (q : ℝ)*D ≤ A) (hβinv : 1/|β| ≤ A)
    (hprod : (B : ℝ)*D*q*|β| * U ≤ A) (hbu : (B : ℝ)*U ≤ A)
    (lo hi : ℕ → ℕ → ℕ)
    (hcap : ∀ k ∈ Icc 1 U, ∀ b ∈ range (B+1), ((hi k b-lo k b : ℕ) : ℝ) ≤ 2*D/(k : ℝ)) :
    (∑ k ∈ Icc 1 U, ∑ b ∈ range (B+1), ‖wave (k*b) (lo k b) (hi k b) ((p : ℝ)/q+β)‖) ≤
      18*A*(1+Real.log (n : ℝ))^2 := by
  let W := 1+Real.log (n : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hW : 1 ≤ W := by unfold W; linarith only [Real.log_nonneg hn1]
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hA : 0 ≤ A := (by positivity : 0 ≤ 1/|β|).trans hβinv
  have hβp : 0 < |β| := abs_pos.mpr hβ
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsum : (∑ k ∈ Icc 1 U, 1/(k : ℝ)) ≤ W := by
    by_cases hu : U = 0
    · simp [hu, hW0]
    apply (real_harmonic_le U).trans
    unfold W
    apply add_le_add_right
    exact Real.log_le_log (by positivity) (by exact_mod_cast hU)
  have expand (k : ℕ) (hk : k∈Icc 1 U) :
      (∑ b ∈ range (B+1), ‖wave (k*b) (lo k b) (hi k b) ((p : ℝ)/q+β)‖) ≤
       (8*(q : ℝ)*D+4*W/|β|)/(k : ℝ) + (4*(B : ℝ)*D*q*|β|+2*(B : ℝ)*W) := by
    have hk' : 0 < k := (mem_Icc.mp hk).1
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    let s := (q : ℝ)*k*|β|
    have hs : 0 < s := by unfold s; positivity
    have hns : 1 ≤ (n : ℝ)*s := by
      calc
        _ ≤ ((n : ℝ)*q*|β|)*(k : ℝ) := hscale.trans
          (le_mul_of_one_le_right (by positivity) hk1)
        _ = _ := by unfold s; ring
    have hfloor : ⌊1/s⌋₊ ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hs).mpr hns)
    have hlog : 1+Real.log (⌊1/s⌋₊ : ℝ) ≤ W := by
      by_cases h : ⌊1/s⌋₊ = 0
      · rw [h, Nat.cast_zero, Real.log_zero, add_zero]
        exact hW
      unfold W
      apply add_le_add_right
      exact Real.log_le_log (by positivity) (by exact_mod_cast hfloor)
    have hlen : 0 ≤ 2*D/(k : ℝ) := by positivity
    calc
      _ ≤ (2*(q : ℝ)+(B : ℝ)*s)*(2*(2*D/(k : ℝ)+(1+Real.log (⌊1/s⌋₊ : ℝ))/s)) :=
        sum_wave_low_den B q k hq hk' p β _ hβ hlen (lo k) (hi k) (hcap k hk)
      _ ≤ (2*(q : ℝ)+(B : ℝ)*s)*(2*(2*D/(k : ℝ)+W/s)) := by
        gcongr
      _ = _ := by unfold s; field_simp; ring
  let R := 8*(q : ℝ)*D+4*W/|β|
  let S := 4*(B : ℝ)*D*q*|β|+2*(B : ℝ)*W
  have hs' : 0 ≤ R := by unfold R; positivity
  have hR : R ≤ 8*A+4*W*A := by
    unfold R
    have h₁ := mul_le_mul_of_nonneg_left hqd (by norm_num : (0 : ℝ) ≤ 8)
    have h₂ := mul_le_mul_of_nonneg_left hβinv (by positivity : 0 ≤ 4*W)
    rw [← mul_div_assoc, mul_one] at h₂
    nlinarith only [h₁,h₂]
  have hS : (U : ℝ)*S ≤ 4*A+2*A*W := by
    unfold S
    have h₁ := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4)
    have h₂ := mul_le_mul_of_nonneg_right hbu (by positivity : 0 ≤ 2*W)
    nlinarith only [h₁,h₂]
  calc
    _ ≤ ∑ k ∈ Icc 1 U, (R/(k : ℝ)+S) := sum_le_sum expand
    _ = R*(∑ k ∈ Icc 1 U, 1/(k : ℝ))+(U : ℝ)*S := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc]
      simp only [add_tsub_cancel_right]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ R*W+(4*A+2*A*W) := add_le_add (mul_le_mul_of_nonneg_left hsum hs') hS
    _ ≤ (8*A+4*W*A)*W+(4*A+2*A*W) := by
      gcongr
    _ ≤ _ := by
      unfold W at *
      nlinarith only [
        mul_nonneg hA (sq_nonneg ((1+Real.log (n : ℝ))-1)),
        mul_nonneg hA (sub_nonneg.mpr hW),
        mul_nonneg hA (sub_nonneg.mpr (one_le_pow₀ hW (n := 2)))]

open GoldbachTransitionSquare

private theorem range_to_Icc (n : ℕ) (f : ℕ → ℂ) (hzero : f 0 = 0) :
    (∑ m ∈ range (n+1), f m) = ∑ m ∈ Icc 1 n, f m := by
  symm
  apply sum_subset
  · intro m hm
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hm).2)
  · intro m hm hnot
    have hr := mem_range.mp hm
    have zero : m=0 := by simp only [mem_Icc, not_and] at hnot; omega
    simpa [zero] using hzero

private theorem band_rows (n U L B : ℕ) (hBn : B≤n) (t : ℝ) :
    fourierSum n (band U L B ArithmeticFunction.vonMangoldt) t =
    ∑ a ∈ Ioc L B, ∑ b ∈ Ioc U (n/a),
      ((lowMoebiusWeight U a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
        phase ((a*b : ℕ)*t) := by
  classical
  let f (a b : ℕ) : ℂ := ((lowMoebiusWeight U a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
        phase ((a*b : ℕ)*t)
  let term (a b : ℕ) : ℂ := if L<a ∧ a≤B ∧ U<b then f a b else 0
  unfold fourierSum
  rw [range_to_Icc _ _ (by simp [band])]
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, term a (m/a) := by
      apply sum_congr rfl
      intro m _
      simp only [band, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
      apply sum_congr rfl
      intro a ha
      have mul_div : a*(m/a) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
      simp only [term, f, phase, GoldbachTransitionSquare.phase, mul_div]
      split_ifs <;> simp
    _ = ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n/a), term a b :=
      finite_divisor_hyperbola n term
    _ = ∑ a ∈ Ioc L B, ∑ b ∈ Icc 1 (n/a), term a b := by
      symm
      apply sum_subset
      · intro a ha
        obtain ⟨hl,hb⟩ := mem_Ioc.mp ha
        exact mem_Icc.mpr ⟨by omega, hb.trans hBn⟩
      · intro a _ ha
        have hn : ¬ (L < a ∧ a ≤ B) := by simpa only [mem_Ioc] using ha
        apply sum_eq_zero
        intro b _
        exact ite_eq_right (fun h => hn ⟨h.1,h.2.1⟩)
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨hL,hB⟩ := mem_Ioc.mp ha
      have hset : (Icc 1 (n/a)).filter (U<·) = Ioc U (n/a) := by
        ext b
        simp only [mem_filter, mem_Icc, mem_Ioc]
        omega
      simp only [term,hL,hB,true_and, ← sum_filter, hset, f]

private theorem swap_rows (n U l r D : ℕ) (hD : 0<D) (hdl : D≤l+1) (f : ℕ → ℕ → ℂ) :
    (∑ a ∈ Ioc l r, ∑ b ∈ Ioc U (n/a), f a b) =
    ∑ b ∈ Ioc U (n/D), ∑ a ∈ Ioc l (min r (n/b)), f a b := by
  classical
  calc
    _ = ∑ a ∈ Ioc l r, ∑ b ∈ Ioc U (n/D), if a*b≤n then f a b else 0 := by
      apply sum_congr rfl
      intro a ha
      have hda : D≤a := hdl.trans (mem_Ioc.mp ha).1
      have hap : 0<a := hD.trans_le hda
      rw [← sum_filter]
      congr 1
      ext b
      simp only [mem_filter, mem_Ioc]
      rw [show a*b≤n ↔ b≤n/a by rw [Nat.le_div_iff_mul_le hap, mul_comm]]
      have hh : n/a ≤ n/D := Nat.div_le_div_left hda hD
      omega
    _ = ∑ b ∈ Ioc U (n/D), ∑ a ∈ Ioc l r, if a*b≤n then f a b else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro b hb
      have hbp : 0<b := Nat.zero_lt_of_lt (mem_Ioc.mp hb).1
      rw [← sum_filter]
      congr 1
      ext a
      simp only [mem_filter, mem_Ioc, le_min_iff]
      rw [← Nat.le_div_iff_mul_le hbp]
      omega

/-- Rewrite the tail Möbius weight as a short divisor sum. -/
private def muR (a : ℕ) : ℝ := ((ArithmeticFunction.moebius a : ℤ) : ℝ)

private theorem low_eq_short' (U a : ℕ) (ha : 1<a) :
    lowMoebiusWeight U a = -shortSieve U a := by
  have hn : a ≠ 1 := by omega
  have z : (∑ d ∈ a.divisors, ArithmeticFunction.moebius d) = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply (f:=ArithmeticFunction.moebius),
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hn]
  have zr : (∑ d ∈ a.divisors, muR d) = 0 := by unfold muR; exact_mod_cast z
  have partition := sum_filter_add_sum_filter_not a.divisors (fun d => U<d) muR
  simp only [not_lt] at partition
  have eqs : a.divisors.filter (fun d => d ≤ U) = (Icc 1 U).filter (fun d => d ∣ a) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hU⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hU⟩,hd⟩
    · rintro ⟨⟨_,hU⟩,hd⟩
      exact ⟨⟨hd,by omega⟩,hU⟩
  rw [eqs,zr] at partition
  apply eq_neg_iff_add_eq_zero.mpr
  unfold shortSieve
  rw [←sum_filter]
  exact partition

private theorem sum_multiples_wave (k l r b : ℕ) (hk : 0 < k) (t : ℝ) :
    (∑ a ∈ (Ioc l r).filter (k ∣ ·), phase ((a*b : ℕ)*t)) =
      wave (k*b) (l/k) (r/k) t := by
  have eqs : (Ioc l r).filter (k ∣ ·) = (Ioc (l/k) (r/k)).image (k*·) := by
    ext a
    simp only [mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨hl,hr⟩,d,hd⟩
      use d
      rw [hd] at hl hr
      exact ⟨⟨(Nat.div_lt_iff_lt_mul hk).mpr (by simpa [Nat.mul_comm] using hl),
        (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hr)⟩,hd.symm⟩
    · rintro ⟨d,⟨hl,hr⟩,rfl⟩
      exact ⟨⟨by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hk).mp hl,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hk).mp hr⟩, dvd_mul_right k d⟩
  rw [eqs, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hk h)]
  unfold wave
  apply sum_congr rfl
  intro a _
  rw [show k*a*b = (k*b)*a by ring]

private theorem convert_inner (U l r b : ℕ) (hl : 1≤l) (t : ℝ) :
    (∑ a ∈ Ioc l r, ((lowMoebiusWeight U a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
      phase ((a*b : ℕ)*t)) =
    ∑ k ∈ Icc 1 U,
      (-(muR k : ℂ)*(ArithmeticFunction.vonMangoldt b : ℝ)) * wave (k*b) (l/k) (r/k) t := by
  classical
  let f (a k : ℕ) : ℂ := if k ∣ a then
      (-(muR k : ℂ)*(ArithmeticFunction.vonMangoldt b : ℝ)) * phase ((a*b : ℕ)*t) else 0
  calc
    _ = ∑ a ∈ Ioc l r, ∑ k ∈ Icc 1 U, f a k := by
      apply sum_congr rfl
      intro a ha
      have hap : 1<a := hl.trans_lt (mem_Ioc.mp ha).1
      rw [low_eq_short' U a hap, shortSieve, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_sum, ← sum_neg_distrib, sum_mul, sum_mul]
      apply sum_congr rfl
      intro k _
      unfold f
      split_ifs
      · rfl
      · simp
    _ = ∑ k ∈ Icc 1 U, ∑ a ∈ Ioc l r, f a k := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      unfold f
      rw [← sum_filter, ← mul_sum, sum_multiples_wave k l r b (mem_Icc.mp hk).1]

set_option maxHeartbeats 600000 in
private theorem stripe_wave_bound (n U l r D : ℕ)
    (hD : 0<D) (hdl : D≤l+1) (hl : 1≤l) (t : ℝ) :
    ‖∑ a ∈ Ioc l r, ∑ b ∈ Ioc U (n/a),
      ((lowMoebiusWeight U a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
        phase ((a*b : ℕ)*t)‖ ≤
      Real.log (n : ℝ) * (∑ k ∈ Icc 1 U, ∑ b ∈ range (n/D+1),
        ‖wave (k*b) (l/k) (min r (n/b)/k) t‖) := by
  let f (a b : ℕ) : ℂ := ((lowMoebiusWeight U a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
        phase ((a*b : ℕ)*t)
  change ‖∑ a ∈ Ioc l r, ∑ b ∈ Ioc U (n/a), f a b‖ ≤ _
  rw [swap_rows n U l r D hD hdl f]
  have formula : (∑ b ∈ Ioc U (n/D), ∑ a ∈ Ioc l (min r (n/b)), f a b) =
      ∑ b ∈ Ioc U (n/D), ∑ k ∈ Icc 1 U,
        (-(muR k : ℂ)*(ArithmeticFunction.vonMangoldt b : ℝ)) * wave (k*b) (l/k) (min r (n/b)/k) t := by
    exact sum_congr rfl (fun b _ => convert_inner U l (min r (n/b)) b hl t)
  rw [formula]
  have hlog : 0 ≤ Real.log (n : ℝ) := by
    by_cases hn : n=0
    · simp [hn]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  calc
    _ ≤ ∑ b ∈ Ioc U (n/D), ∑ k ∈ Icc 1 U,
        ‖(-(muR k : ℂ)*(ArithmeticFunction.vonMangoldt b : ℝ)) * wave (k*b) (l/k) (min r (n/b)/k) t‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ b ∈ Ioc U (n/D), ∑ k ∈ Icc 1 U,
        Real.log (n : ℝ) * ‖wave (k*b) (l/k) (min r (n/b)/k) t‖ := by
      apply sum_le_sum
      intro b hb
      apply sum_le_sum
      intro k _
      have hbn : b≤n := ((mem_Ioc.mp hb).2).trans (Nat.div_le_self n D)
      have hb0 : 0<b := Nat.zero_lt_of_lt (mem_Ioc.mp hb).1
      have hblog : Real.log (b : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast hb0) (by exact_mod_cast hbn)
      have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans hblog
      have hμ : |muR k| ≤ 1 := by
        unfold muR
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right hμ ArithmeticFunction.vonMangoldt_nonneg).trans (by simpa using hΛ)
    _ = ∑ b ∈ Ioc U (n/D), Real.log (n : ℝ) * (∑ k ∈ Icc 1 U,
        ‖wave (k*b) (l/k) (min r (n/b)/k) t‖) := by
      apply sum_congr rfl
      intro b _
      exact (mul_sum (Icc 1 U) (fun k => ‖wave (k*b) (l/k) (min r (n/b)/k) t‖)
        (Real.log (n : ℝ))).symm
    _ = Real.log (n : ℝ) * (∑ b ∈ Ioc U (n/D), ∑ k ∈ Icc 1 U,
        ‖wave (k*b) (l/k) (min r (n/b)/k) t‖) := by
      exact (mul_sum (Ioc U (n/D)) (fun b => ∑ k ∈ Icc 1 U,
        ‖wave (k*b) (l/k) (min r (n/b)/k) t‖) (Real.log (n : ℝ))).symm
    _ = Real.log (n : ℝ) * ∑ k ∈ Icc 1 U, ∑ b ∈ Ioc U (n/D),
        ‖wave (k*b) (l/k) (min r (n/b)/k) t‖ := by
      exact congrArg (fun z : ℝ => Real.log (n : ℝ)*z) sum_comm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hlog
      apply sum_le_sum
      intro k hk
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
      intro b hb
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hb).2)

private theorem stripe_length {l r D k b n : ℕ} (hk : 0<k) (hr : r ≤ 2*D) :
    ((min r (n/b)/k-l/k : ℕ) : ℝ) ≤ 2*(D : ℝ)/(k : ℝ) := by
  have hp : (0:ℝ)<k := by exact_mod_cast hk
  apply (le_div_iff₀ hp).mpr
  have hmul : (min r (n/b)/k-l/k)*k ≤ 2*D := by
    exact (Nat.mul_le_mul_right k (Nat.sub_le ..)).trans
      ((Nat.div_mul_le_self _ _).trans ((min_le_left _ _).trans hr))
  exact_mod_cast hmul

private theorem stripe_low_den (n U l r D q : ℕ) (hD : 0<D) (hdl : D≤l+1) (hl : 1≤l)
    (hr : r≤2*D) (hn : 0<n) (hU : U≤n) (hq : 0<q) (p : ℤ) (β A : ℝ)
    (hβ : β ≠ 0) (hscale : 1 ≤ (n : ℝ)*q*|β|) (hqd : (q : ℝ)*D ≤ A)
    (hβinv : 1/|β| ≤ A) (hprod : ((n/D : ℕ) : ℝ)*D*q*|β| * U ≤ A)
    (hbu : ((n/D : ℕ) : ℝ)*U ≤ A) :
    ‖∑ a ∈ Ioc l r, ∑ b ∈ Ioc U (n/a),
      ((lowMoebiusWeight U a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
      phase ((a*b : ℕ)*((p : ℝ)/q+β))‖ ≤
    Real.log (n : ℝ) * (18*A*(1+Real.log (n : ℝ))^2) := by
  apply (stripe_wave_bound n U l r D hD hdl hl _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn)))
  exact sum_right_waves n (n/D) U q hn hU hq p β D A hβ (Nat.cast_nonneg D) hscale hqd hβinv hprod hbu
    (fun k _ => l/k) (fun k b => min r (n/b)/k)
    fun k hk b _ => stripe_length (b:=b) (n:=n) (mem_Icc.mp hk).1 hr

private theorem low_rational_budget (n U D q : ℕ) (hn : 0<n) (hD : 0<D)
    (β : ℝ) (hβ : β ≠ 0) (hqu : (q : ℝ) ≤ (n : ℝ)^(1/38:ℝ))
    (hU : (U : ℝ) ≤ (n : ℝ)^(1/16:ℝ)) (hDu : (D : ℝ) ≤ (n : ℝ)^(2/3:ℝ))
    (hDl : (n : ℝ)^(1/3:ℝ) ≤ 2*(D : ℝ))
    (hβlo : (n : ℝ)^(-(2/3:ℝ)) ≤ (q : ℝ)*|β|)
    (hβhi : (q : ℝ)*|β| ≤ (n : ℝ)^(1/38-1/2:ℝ)) :
    let A := 2*(n : ℝ)^(35/48:ℝ)
    1 ≤ (n : ℝ)*q*|β| ∧ (q : ℝ)*D ≤ A ∧ 1/|β| ≤ A ∧
      ((n/D : ℕ) : ℝ)*D*q*|β| * U ≤ A ∧ ((n/D : ℕ) : ℝ)*U ≤ A := by
  intro A
  let x := (n : ℝ)
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n from hn)
  have xp : 0 < x := zero_lt_one.trans_le hx
  have hβp : 0 < |β| := abs_pos.mpr hβ
  have base : 1 ≤ x^(2/3:ℝ)*((q : ℝ)*|β|) := by
    have h := mul_le_mul_of_nonneg_left hβlo (by positivity : 0 ≤ x^(2/3:ℝ))
    change x^(2/3:ℝ)*x^(-(2/3:ℝ)) ≤ _ at h
    rw [← Real.rpow_add xp, add_neg_cancel, Real.rpow_zero] at h
    exact h
  have hxl : x^(2/3:ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (2/3:ℝ) ≤ 1))
  have hxn : x^(1/3:ℝ)*x^(2/3:ℝ) = x := by
    rw [← Real.rpow_add xp, show (1/3:ℝ)+2/3=1 by norm_num, Real.rpow_one]
  have hdiv : ((n/D : ℕ) : ℝ)*(D : ℝ) ≤ x := by
    change ((n/D : ℕ) : ℝ)*(D : ℝ) ≤ (n : ℝ)
    exact_mod_cast Nat.div_mul_le_self n D
  have hγ : 0 ≤ x^(35/48:ℝ) := by positivity
  have leA : x^(35/48:ℝ) ≤ A := by change x^(35/48:ℝ) ≤ 2*x^(35/48:ℝ); linarith only [hγ]
  have small_prod : (q : ℝ)*x^(2/3:ℝ) ≤ x^(35/48:ℝ) := by
    calc
      _ ≤ x^(1/38:ℝ)*x^(2/3:ℝ) := mul_le_mul_of_nonneg_right hqu (by positivity)
      _ = x^((1/38:ℝ)+2/3) := (Real.rpow_add xp ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hB : ((n/D : ℕ) : ℝ) ≤ 2*x^(2/3:ℝ) := by
    apply le_of_mul_le_mul_right (a := x^(1/3:ℝ)) _ (by positivity)
    calc
      (((n/D : ℕ) : ℝ))*x^(1/3:ℝ) ≤ 2*(((n/D : ℕ) : ℝ)*(D : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hDl (show (0 : ℝ) ≤ ((n/D : ℕ) : ℝ) by positivity)
        linarith only [h]
      _ ≤ 2*x := by linarith only [hdiv]
      _ = 2*(x^(1/3:ℝ)*x^(2/3:ℝ)) := congrArg (fun z : ℝ => 2*z) hxn.symm
      _ = (2*x^(2/3:ℝ))*x^(1/3:ℝ) := by ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact base.trans (by
      simpa only [mul_assoc, x] using mul_le_mul_of_nonneg_right hxl
        (show (0:ℝ) ≤ (q : ℝ)*|β| by positivity))
  · exact ((mul_le_mul_of_nonneg_left hDu (Nat.cast_nonneg q)).trans small_prod).trans leA
  · have upper : 1/|β| ≤ (q : ℝ)*x^(2/3:ℝ) := (div_le_iff₀ hβp).mpr
      (by linarith only [base])
    exact upper.trans (small_prod.trans leA)
  · calc
      _ = (((n/D : ℕ) : ℝ)*(D : ℝ))*((q : ℝ)*|β|)*(U : ℝ) := by ring
      _ ≤ x*x^(1/38-1/2:ℝ)*x^(1/16:ℝ) := by gcongr
      _ = x^(1:ℝ)*x^(1/38-1/2:ℝ)*x^(1/16:ℝ) := by rw [Real.rpow_one]
      _ = x^((1:ℝ)+(1/38-1/2)+1/16) := by
        rw [← Real.rpow_add xp, ← Real.rpow_add xp]
      _ ≤ x^(35/48:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ ≤ A := leA
  · calc
      _ ≤ (2*x^(2/3:ℝ))*x^(1/16:ℝ) := by gcongr
      _ = A := by
        change (2*x^(2/3:ℝ))*x^(1/16:ℝ) = 2*x^(35/48:ℝ)
        rw [mul_assoc, ← Real.rpow_add xp]
        norm_num

private theorem dyadic_stripe (L B i : ℕ) :
    ((Ioc L B).filter (fun a => Nat.log 2 a = i)) =
      Ioc (max L (2^i-1)) (min B (2*2^i-1)) := by
  ext a
  simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
  by_cases ha : a=0
  · simp [ha]
  have hD : 0 < 2^i := by positivity
  have hlog := Nat.log_eq_iff (b:=2) (m:=i) (n:=a) (Or.inr ⟨by decide,ha⟩)
  rw [hlog, pow_succ]
  omega

private theorem log2_le_two_log (n : ℕ) : (Nat.log 2 n : ℝ) ≤ 2*Real.log (n : ℝ) := by
  have h := Real.natLog_le_logb n 2
  rw [Real.logb] at h
  norm_num only [Nat.cast_ofNat] at h
  have hB : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have ha : 0 < Real.log 2 := by linarith
  have h₁ := (le_div_iff₀ ha).mp h
  have h₂ := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (Nat.log 2 n) : (0:ℝ) ≤ _)
  nlinarith only [h₁,h₂]

/-- The high B13 band at a low-denominator deep-tail rational approximation. -/
theorem right_band_low_rational (n q : ℕ) (hn : 0<n) (hq : 0<q) (p : ℤ) (β : ℝ)
    (hβ : β ≠ 0) (hqu : (q : ℝ) ≤ (n : ℝ)^(1/38:ℝ))
    (hβlo : (n : ℝ)^(-(2/3:ℝ)) ≤ (q : ℝ)*|β|)
    (hβhi : (q : ℝ)*|β| ≤ (n : ℝ)^(1/38-1/2:ℝ)) :
    let U := ⌊(n : ℝ)^(1/16:ℝ)⌋₊
    let L := ⌊(n : ℝ)^(1/3:ℝ)⌋₊
    let B := ⌊(n : ℝ)^(2/3:ℝ)⌋₊
    ‖fourierSum n (band U L B ArithmeticFunction.vonMangoldt) ((p : ℝ)/q+β)‖ ≤
      72*(n : ℝ)^(35/48:ℝ)*(1+Real.log (n : ℝ))^4 := by
  intro U L B
  let x := (n : ℝ)
  let t := (p : ℝ)/q+β
  let A := 2*x^(35/48:ℝ)
  let W := 1+Real.log x
  let c := Real.log x * (18*A*W^2)
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n from hn)
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hc : 0 ≤ c := by unfold c A W; have h := Real.log_nonneg hx; positivity
  have hUr : (U : ℝ) ≤ x^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hU : U≤n := Nat.floor_le_of_le
    (by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/16:ℝ) ≤ 1)))
  have hB : B≤n := Nat.floor_le_of_le
    (by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (2/3:ℝ) ≤ 1)))
  have hBr : (B : ℝ) ≤ x^(2/3:ℝ) := Nat.floor_le (by positivity)
  have hL : 1 ≤ L := Nat.le_floor
    (by simpa only [Nat.cast_one] using Real.one_le_rpow hx (by norm_num : (0:ℝ)≤1/3))
  let f (a : ℕ) : ℂ := ∑ b ∈ Ioc U (n/a),
    ((lowMoebiusWeight U a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) * phase ((a*b : ℕ)*t)
  let stripes (i : ℕ) := (Ioc L B).filter (fun a => Nat.log 2 a = i)
  have split : fourierSum n (band U L B ArithmeticFunction.vonMangoldt) t =
      ∑ i ∈ range (Nat.log 2 B+1), ∑ a ∈ stripes i, f a := by
    rw [band_rows n U L B hB t]
    apply (sum_fiberwise_of_maps_to _ _).symm
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Ioc.mp ha).2))
  have each (i : ℕ) : ‖∑ a ∈ stripes i, f a‖ ≤ c := by
    let D := 2^i
    let lower := max L (D-1)
    let upper := min B (2*D-1)
    have st : stripes i = Ioc lower upper := dyadic_stripe L B i
    rw [st]
    by_cases hne : (Ioc lower upper).Nonempty
    · obtain ⟨a,ha⟩ := hne
      obtain ⟨ha₁,ha₂⟩ := mem_Ioc.mp ha
      have hD : 0 < D := by unfold D; positivity
      have hdl : D≤lower+1 := by have := le_max_right L (D-1); unfold lower; omega
      have hlo : 1≤lower := hL.trans (le_max_left _ _)
      have hau : upper ≤ 2*D := (min_le_right _ _).trans (Nat.sub_le ..)
      have hDu : (D : ℝ) ≤ x^(2/3:ℝ) := by
        have hab : a≤B := ha₂.trans (min_le_left _ _)
        have hd : D≤a := hdl.trans ha₁
        exact (by exact_mod_cast hd.trans hab : (D : ℝ) ≤ B).trans hBr
      have hDl : x^(1/3:ℝ) ≤ 2*(D : ℝ) := by
        have h : L+1 ≤ a := (le_max_left L (D-1)).trans_lt ha₁
        have hl : x^(1/3:ℝ) < (L : ℝ)+1 := Nat.lt_floor_add_one _
        have h' : (L : ℝ)+1 ≤ (a : ℝ) := by exact_mod_cast h
        have h'' : (a : ℝ) ≤ 2*(D : ℝ) := by exact_mod_cast ha₂.trans hau
        exact hl.le.trans (h'.trans h'')
      obtain ⟨hs,hqd,hinv,hprod,hbu⟩ := low_rational_budget n U D q hn hD β hβ hqu hUr hDu hDl hβlo hβhi
      exact stripe_low_den n U lower upper D q hD hdl hlo hau hn hU hq p β A hβ hs hqd hinv hprod hbu
    · have hempty := not_nonempty_iff_eq_empty.mp hne
      simpa only [hempty,sum_empty,norm_zero] using hc
  have hcount : ((Nat.log 2 B+1 : ℕ) : ℝ) ≤ 2*W := by
    have ht := log2_le_two_log n
    have hMon : (Nat.log 2 B : ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_mono_right hB
    push_cast
    unfold W x
    linarith only [ht,hMon]
  change ‖fourierSum n (band U L B _) t‖ ≤ _
  rw [split]
  calc
    _ ≤ ∑ i ∈ range (Nat.log 2 B + 1), ‖∑ a ∈ stripes i, f a‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (Nat.log 2 B + 1), c := sum_le_sum fun i _ => each i
    _ = ((Nat.log 2 B + 1 : ℕ) : ℝ)*c := by simp
    _ ≤ (2*W)*c := mul_le_mul_of_nonneg_right hcount hc
    _ ≤ _ := by
      unfold c A
      have hL0 : Real.log x ≤ W := by unfold W; linarith
      have he : 0 ≤ (2*W)*(18*(2*x^(35/48:ℝ))*W^2) := by
        have := Real.log_nonneg hx
        unfold W
        positivity
      have hf := mul_le_mul_of_nonneg_right hL0 he
      unfold x at *
      nlinarith only [hf]

end
end B13RightGeometry

end

section

namespace B13LeftOverlap

open Finset

private theorem integer_witness_difference
    {a b y e : ℝ} {u v : ℤ}
    (ha : |a-y-u| ≤ e) (hb : |b-y-v| ≤ e) :
    |(b-a)-((v-u : ℤ) : ℝ)| ≤ 2*e := by
  have h := abs_sub (b-y-v) (a-y-u)
  calc
    |(b-a)-((v-u : ℤ) : ℝ)| = |(b-y-v)-(a-y-u)| := by push_cast; congr 1; ring
    _ ≤ |b-y-v|+|a-y-u| := h
    _ ≤ 2*e := by linarith

private theorem rational_error
    {p k : ℤ} {q r : ℕ} {β e : ℝ} (hq : 0 < q)
    (h : |(r:ℝ)*((p:ℝ)/q+β)-k| ≤ e) :
    |(((p*(r:ℤ)-(q:ℤ)*k : ℤ) : ℝ))| ≤ (q:ℝ)*(e+r*|β|) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr : (0:ℝ) ≤ r := by positivity
  have hraw : |(r:ℝ)*((p:ℝ)/q)-k| ≤ e+r*|β| := by
    calc
      _ = |((r:ℝ)*((p:ℝ)/q+β)-k)-(r:ℝ)*β| := by congr 1; ring
      _ ≤ |(r:ℝ)*((p:ℝ)/q+β)-k| + |(r:ℝ)*β| := abs_sub _ _
      _ ≤ e+r*|β| := by simpa only [abs_mul, abs_of_nonneg hr] using
        (add_le_add h (le_refl |(r:ℝ)*β|))
  have hcast : (((p*(r:ℤ)-(q:ℤ)*k : ℤ) : ℝ)) =
      (q:ℝ)*((r:ℝ)*((p:ℝ)/q)-k) := by
    push_cast
    field_simp [hq'.ne']
  rw [hcast, abs_mul, abs_of_pos hq']
  exact mul_le_mul_of_nonneg_left hraw hq'.le

private theorem rational_witness
    {p k : ℤ} {q r : ℕ} {β e : ℝ} (hq : 0 < q)
    (h : |(r:ℝ)*((p:ℝ)/q+β)-k| ≤ e)
    (hsmall : (q:ℝ)*(e+r*|β|) < 1) :
    p*(r:ℤ) = (q:ℤ)*k := by
  have habs := (rational_error hq h).trans_lt hsmall
  have hint : |p*(r:ℤ)-(q:ℤ)*k| < 1 := by exact_mod_cast habs
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hint)

private theorem count_single_residue
    {s : Finset ℕ} {lo hi q : ℕ}
    (hmem : ∀ a ∈ s, lo ≤ a ∧ a ≤ hi ∧ q ∣ a-lo) :
    (s.card - 1)*q ≤ hi-lo := by
  have hcount : s.card ≤ (hi-lo)/q+1 := by
    let f := fun a : ℕ => (a-lo)/q
    have hmaps : ∀ a ∈ s, f a ∈ Finset.range ((hi-lo)/q+1) := by
      intro a ha
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (hmem a ha).2.1 lo))
    have hinj : Set.InjOn f ↑s := by
      intro a ha b hb heq
      have ha' := hmem a ha
      have hb' := hmem b hb
      have haMul := Nat.div_mul_cancel ha'.2.2
      have hbMul := Nat.div_mul_cancel hb'.2.2
      change (a-lo)/q = (b-lo)/q at heq
      rw [heq, hbMul] at haMul
      omega
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  exact (Nat.mul_le_mul_right q (Nat.sub_le_iff_le_add.mpr hcount)).trans
    (Nat.div_mul_le_self _ _)

theorem low_rational_overlap
    {s : Finset ℕ} {D q : ℕ} {H β y : ℝ} {p : ℤ}
    (hH : 0 < H) (hq : 0 < q) (hcop : Int.gcd (q:ℤ) p = 1)
    (hsplit : (q:ℝ)*(4*(D:ℝ)/H+(D:ℝ)*|β|) < 1)
    (hs : ∀ a ∈ s, D ≤ a ∧ a ≤ 2*D ∧ ∃ z : ℤ,
      |(a:ℝ)*((p:ℝ)/q+β)-y-z| ≤ 2*(D:ℝ)/H) :
    ((s.card-1:ℕ):ℝ)*(q:ℝ)*max 1 (H*|β|) ≤ 4*(D:ℝ) := by
  obtain rfl | hne := s.eq_empty_or_nonempty
  · simp
  let lo := s.min' hne
  let hi := s.max' hne
  have hlo : lo ∈ s := s.min'_mem hne
  have hhi : hi ∈ s := s.max'_mem hne
  have pair (a : ℕ) (ha : a ∈ s) :
      q ∣ a-lo ∧ ((a-lo:ℕ):ℝ)*|β| ≤ 4*(D:ℝ)/H := by
    have hloa : lo ≤ a := s.min'_le a ha
    have hdiam : a-lo ≤ D := by have := (hs _ hlo).1; have := (hs _ ha).2.1; omega
    obtain ⟨u,hu⟩ := (hs _ hlo).2.2
    obtain ⟨v,hv⟩ := (hs _ ha).2.2
    have hrange : |((a-lo:ℕ):ℝ)*((p:ℝ)/q+β)-((v-u:ℤ):ℝ)| ≤ 4*(D:ℝ)/H := by
      have h := integer_witness_difference hu hv
      rw [Nat.cast_sub hloa, sub_mul]
      convert h using 1
      ring
    have hsmall : (q:ℝ)*(4*(D:ℝ)/H+((a-lo:ℕ):ℝ)*|β|) < 1 := by
      apply lt_of_le_of_lt _ hsplit
      gcongr
    have hw := rational_witness hq hrange hsmall
    have hdInt : (q:ℤ) ∣ ((a-lo:ℕ):ℤ) :=
      Int.dvd_of_dvd_mul_right_of_gcd_one ⟨v-u, hw⟩ hcop
    have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
    have join : ((a-lo:ℕ):ℝ)*((p:ℝ)/q) = ((v-u:ℤ):ℝ) := by
      rw [← mul_div_assoc]
      apply (div_eq_iff hqR.ne').2
      exact_mod_cast (by simpa only [mul_comm] using hw :
        ((a-lo:ℕ):ℤ)*p = (v-u)*(q:ℤ))
    refine ⟨Int.natCast_dvd_natCast.mp hdInt, ?_⟩
    rw [mul_add,join,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hrange
    exact hrange
  have hc := count_single_residue (lo:=lo) (hi:=hi)
    (fun a ha => ⟨s.min'_le a ha,s.le_max' a ha,(pair a ha).1⟩)
  have hcR : ((s.card-1:ℕ):ℝ)*(q:ℝ) ≤ ((hi-lo:ℕ):ℝ) := by exact_mod_cast hc
  have hd : ((hi-lo:ℕ):ℝ) ≤ D := by
    exact_mod_cast (by have := (hs _ hlo).1; have := (hs _ hhi).2.1; omega : hi-lo ≤ D)
  have hb := (pair hi hhi).2
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · rw [mul_one]
    linarith
  · have hbound := mul_le_mul_of_nonneg_right hcR (abs_nonneg β)
    calc
      _ = (((s.card-1:ℕ):ℝ)*(q:ℝ)*|β|)*H := by ring
      _ ≤ (4*(D:ℝ)/H)*H := mul_le_mul_of_nonneg_right (hbound.trans hb) hH.le
      _ = 4*(D:ℝ) := by field_simp

theorem rational_overlap_by_residues
    {s : Finset ℕ} {D q K : ℕ} {H β y : ℝ} {p : ℤ}
    (hq : 0<q) (hcop : Int.gcd (q:ℤ) p = 1)
    (hres : (q:ℝ)*(4*(D:ℝ)/H+(D:ℝ)*|β|) ≤ (K:ℝ))
    (hs : ∀ a ∈ s, D≤a ∧ a≤2*D ∧ ∃ z : ℤ,
      |(a:ℝ)*((p:ℝ)/q+β)-y-z| ≤ 2*(D:ℝ)/H) :
    s.card ≤ (D/q+1)*(2*K+1) := by
  classical
  obtain rfl | hne := s.eq_empty_or_nonempty
  · simp
  let lo := s.min' hne
  have hlo : lo ∈ s := s.min'_mem hne
  obtain ⟨u,hu⟩ := (hs _ hlo).2.2
  let r (a : {a : ℕ // a ∈ s}) : ℕ := a.val-lo
  let k (a : {a : ℕ // a ∈ s}) : ℤ := Classical.choose (hs _ a.property).2.2-u
  let z (a : {a : ℕ // a ∈ s}) : ℤ := p*(r a:ℤ)-(q:ℤ)*k a
  let f (a : {a : ℕ // a ∈ s}) : ℕ × ℤ := ((r a)/q,z a)
  have bound (a : {a : ℕ // a ∈ s}) : r a ≤ D := by
    have := (hs _ hlo).1
    have := (hs _ a.property).2.1
    dsimp only [r]
    omega
  have maps (a : {a : ℕ // a ∈ s}) (ha : a ∈ s.attach) :
      f a ∈ Finset.range (D/q+1) ×ˢ Finset.Icc (-(K:ℤ)) (K:ℤ) := by
    have hloa : lo ≤ a.val := s.min'_le _ a.property
    have hrange : |(r a:ℝ)*((p:ℝ)/q+β)-(k a:ℝ)| ≤ 4*(D:ℝ)/H := by
      have h := integer_witness_difference hu (Classical.choose_spec (hs _ a.property).2.2)
      dsimp only [r,k]
      rw [Nat.cast_sub hloa, sub_mul]
      convert h using 1
      ring
    have hzR : |(z a:ℝ)| ≤ K := by
      apply (rational_error hq hrange).trans
      apply le_trans _ hres
      gcongr
      exact_mod_cast (bound a)
    have hz : |z a| ≤ (K:ℤ) := by exact_mod_cast hzR
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (bound a))),
      Finset.mem_Icc.mpr (abs_le.mp hz)⟩
  have inj : Set.InjOn f ↑s.attach := by
    intro a ha b hb hab
    have hdiv : r a / q = r b / q := congrArg Prod.fst hab
    have hmod : r a ≡ r b [MOD q] := by
      have hz : z a = z b := congrArg Prod.snd hab
      have hmul : p*((r b:ℤ)-(r a:ℤ)) = (q:ℤ)*(k b-k a) := by
        dsimp only [z] at hz
        linarith only [hz]
      exact Nat.modEq_iff_dvd.mpr
        (Int.dvd_of_dvd_mul_right_of_gcd_one ⟨k b-k a,hmul⟩ hcop)
    have hre : r a = r b := by
      have h := Nat.mod_add_div (r a) q
      rw [show r a % q = r b % q from hmod,hdiv,Nat.mod_add_div] at h
      exact h.symm
    apply Subtype.ext
    have hloa := s.min'_le _ a.property
    have hlob := s.min'_le _ b.property
    dsimp only [r] at hre
    omega
  have hcount := Finset.card_le_card_of_injOn f maps inj
  rw [Finset.card_attach, Finset.card_product, Finset.card_range, Int.card_Icc] at hcount
  convert hcount using 1
  congr 1
  omega

theorem overlap_witness_of_interval
    {a D : ℕ} {H α x y : ℝ}
    (hH : 0 < H) (ha : a ≤ 2*D) (hclose : |α-x| ≤ 1/H)
    (himage : ∃ z : ℤ, (a:ℝ)*x = y+z) :
    ∃ z : ℤ, |(a:ℝ)*α-y-z| ≤ 2*(D:ℝ)/H := by
  obtain ⟨z,hz⟩ := himage
  refine ⟨z,?_⟩
  rw [show (a:ℝ)*α-y-z = (a:ℝ)*(α-x) by linarith only [hz],
    abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
  calc
    _ ≤ (a:ℝ)*(1/H) := mul_le_mul_of_nonneg_left hclose (Nat.cast_nonneg a)
    _ ≤ 2*(D:ℝ)*(1/H) := by gcongr; exact_mod_cast ha
    _ = _ := by ring

theorem low_rational_overlap_bound
    {s : Finset ℕ} {D q : ℕ} {H β y : ℝ} {p : ℤ}
    (hH : 0 < H) (hq : 0 < q) (hcop : Int.gcd (q:ℤ) p = 1)
    (hsplit : (q:ℝ)*(4*(D:ℝ)/H+(D:ℝ)*|β|) < 1)
    (hsmall : (q:ℝ)*max 1 (H*|β|) ≤ D)
    (hs : ∀ a ∈ s, D ≤ a ∧ a ≤ 2*D ∧ ∃ z : ℤ,
      |(a:ℝ)*((p:ℝ)/q+β)-y-z| ≤ 2*(D:ℝ)/H) :
    (s.card:ℝ) ≤ 5*(D:ℝ)/((q:ℝ)*max 1 (H*|β|)) := by
  let R : ℝ := (q:ℝ)*max 1 (H*|β|)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp : 0<R := mul_pos hq' (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hc := low_rational_overlap hH hq hcop hsplit hs
  have hc' : ((s.card-1:ℕ):ℝ)*R ≤ 4*(D:ℝ) := by
    simpa [R,mul_assoc] using hc
  have hcast : (s.card:ℝ) ≤ ((s.card-1:ℕ):ℝ)+1 := by
    exact_mod_cast (by omega : s.card ≤ s.card-1+1)
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (((s.card-1:ℕ):ℝ)+1)*R := mul_le_mul_of_nonneg_right hcast hp.le
    _ = ((s.card-1:ℕ):ℝ)*R+R := by ring
    _ ≤ 5*(D:ℝ) := by
      change R ≤ D at hsmall
      linarith

theorem high_rational_overlap
    {s : Finset ℕ} {D q : ℕ} {H M β y : ℝ} {p : ℤ}
    (hH : 0 < H) (hM : 0 < M) (hq : 0 < q) (hcop : Int.gcd (q:ℤ) p = 1)
    (hdiam : (D:ℝ)^2 ≤ H) (hDM : (D:ℝ)*M ≤ H)
    (hlo : M ≤ (q:ℝ)) (hhi : (q:ℝ)*M ≤ H) (happrox : (q:ℝ)*H*|β| ≤ M)
    (hs : ∀ a ∈ s, D ≤ a ∧ a ≤ 2*D ∧ ∃ z : ℤ,
      |(a:ℝ)*((p:ℝ)/q+β)-y-z| ≤ 2*(D:ℝ)/H) :
    (s.card:ℝ) ≤ 13*(1+(D:ℝ)/M) := by
  let L : ℝ := (q:ℝ)*(4*(D:ℝ)/H+(D:ℝ)*|β|)
  let K := ⌈L⌉₊
  have hL : 0≤L := by dsimp [L]; positivity
  have hK : L ≤ (K:ℝ) := Nat.le_ceil L
  have hklt : (K:ℝ) < L+1 := Nat.ceil_lt_add_one hL
  have hcard := rational_overlap_by_residues hq hcop hK hs
  have hc : (s.card:ℝ) ≤ (((D/q:ℕ):ℝ)+1)*(2*(K:ℝ)+1) := by exact_mod_cast hcard
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hdq : ((D/q:ℕ):ℝ) ≤ (D:ℝ)/q := by
    apply (le_div_iff₀ hqr).mpr
    exact_mod_cast (Nat.div_mul_le_self D q)
  have hscale : (q:ℝ)*(D:ℝ)*|β| ≤ 1 := by
    apply le_of_mul_le_mul_right (a:=H) _ hH
    calc
      _ = (D:ℝ)*((q:ℝ)*H*|β|) := by ring
      _ ≤ (D:ℝ)*M := mul_le_mul_of_nonneg_left happrox (Nat.cast_nonneg D)
      _ ≤ 1*H := by simpa using hDM
  have hfreq : (q:ℝ)*(D:ℝ)/H ≤ (D:ℝ)/M := by
    apply (div_le_div_iff₀ hH hM).2
    calc
      _ = (D:ℝ)*((q:ℝ)*M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg D)
  have hrow : (D:ℝ)/q ≤ (D:ℝ)/M :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg D) hM hlo
  have hc' : 2*(K:ℝ)+1 ≤ 8*(q:ℝ)*(D:ℝ)/H+5 := by
    calc
      _ ≤ 2*(L+1)+1 := by linarith only [hklt]
      _ = 8*(q:ℝ)*(D:ℝ)/H+2*((q:ℝ)*(D:ℝ)*|β|)+3 := by dsimp [L]; ring
      _ ≤ _ := by linarith only [hscale]
  calc
    _ ≤ ((D:ℝ)/q+1)*(8*(q:ℝ)*(D:ℝ)/H+5) := by
      apply hc.trans
      exact mul_le_mul (add_le_add hdq le_rfl) hc' (by positivity) (by positivity)
    _ = 8*((D:ℝ)^2/H)+8*((q:ℝ)*(D:ℝ)/H)+5*((D:ℝ)/q)+5 := by
      field_simp
      ring
    _ ≤ 13*(1+(D:ℝ)/M) := by
      have h := (div_le_iff₀ hH).2 (by simpa using hdiam : (D:ℝ)^2 ≤ 1*H)
      linarith only [h,hfreq,hrow]

open MeasureTheory

theorem integral_of_bounded_overlap
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (I : ι → Set α) (hI : ∀ i∈s, MeasurableSet (I i))
    (f : α → ℝ) (hf : Integrable f μ) (hfneg : ∀ x, 0 ≤ f x) (K : ℝ)
    (hcount : ∀ x, ∑ i ∈ s, (I i).indicator (fun _ : α => (1:ℝ)) x ≤ K) :
    (∑ i ∈ s, ∫ x in I i, f x ∂μ) ≤ K*(∫ x, f x ∂μ) := by
  classical
  have eq (i : ι) (hi : i∈s) :
      (∫ x in I i, f x ∂μ) = ∫ x, (I i).indicator f x ∂μ :=
    (integral_indicator (hI i hi)).symm
  rw [sum_congr rfl eq, ← integral_finsetSum _ fun i hi => hf.indicator (hI i hi),
    ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ fun i hi => hf.indicator (hI i hi))
    (hf.const_mul K)
  intro x
  have h (i : ι) : (I i).indicator f x =
      (I i).indicator (fun _ : α => (1:ℝ)) x * f x := by
    by_cases hi : x ∈ I i <;> simp [hi]
  simp_rw [h, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hcount x) (hfneg x)

open scoped Pointwise

def wrappedImage (a : ℕ) (E : Set ℝ) : Set UnitAddCircle :=
  (fun t : ℝ => (((a:ℝ)*t : ℝ) : UnitAddCircle)) '' E

theorem wrapped_change_of_variables
    (a : ℕ) (ha : 0<a) {E : Set ℝ} (hE : MeasurableSet E) {l r : ℝ}
    (hsub : E ⊆ Set.Ioc l r) (hlen : (a:ℝ)*(r-l) ≤ 1) :
    MeasurableSet (wrappedImage a E) ∧
    ∀ f : UnitAddCircle → ℝ,
      (∫ t in E, f (((a:ℝ)*t : ℝ) : UnitAddCircle)) =
        (a:ℝ)⁻¹*(∫ y in wrappedImage a E, f y) := by
  let A : ℝ := a
  have hA : 0 < A := Nat.cast_pos.mpr ha
  let S : Set ℝ := A • E
  let left : ℝ := A*l
  let I : Set ℝ := Set.Ioc left (left+1)
  have hSI : S ⊆ I := by
    rintro u ⟨t,ht,rfl⟩
    have hd := hsub ht
    change left < A*t ∧ A*t ≤ left+1
    constructor
    · exact mul_lt_mul_of_pos_left hd.1 hA
    · have H := mul_le_mul_of_nonneg_left hd.2 hA.le
      dsimp [left,A] at *
      nlinarith only [H,hlen]
  have hS : MeasurableSet S := by
    have heq : S = (fun x : ℝ => A⁻¹*x) ⁻¹' E := by
      ext x
      exact Set.mem_smul_set_iff_inv_smul_mem₀ hA.ne' E x
    rw [heq]
    exact hE.preimage (measurable_const.mul measurable_id)
  let rep := AddCircle.measurableEquivIoc (1:ℝ) left
  have hrep (y : UnitAddCircle) : ((rep y : ℝ) : UnitAddCircle) = y :=
    AddCircle.coe_equivIoc
  have hpull : wrappedImage a E = (fun y : UnitAddCircle => (rep y : ℝ)) ⁻¹' S := by
    ext y; constructor
    · rintro ⟨t,ht,rfl⟩
      change (rep (((A*t : ℝ) : UnitAddCircle)) : ℝ) ∈ S
      have hu : A*t ∈ S := ⟨t,ht,rfl⟩
      change (AddCircle.equivIoc (1:ℝ) left (((A*t : ℝ) : UnitAddCircle)) : ℝ) ∈ S
      rw [AddCircle.equivIoc_coe_of_mem (hSI hu)]
      exact hu
    · rintro ⟨t,ht,heq⟩
      refine ⟨t,ht,?_⟩
      change ((A*t : ℝ) : UnitAddCircle) = y
      have hh : A*t = (rep y : ℝ) := heq
      rw [hh,hrep]
  have hW : MeasurableSet (wrappedImage a E) := by
    rw [hpull]
    exact hS.preimage (measurable_subtype_coe.comp rep.measurable)
  have hpre : I ∩ (fun y : ℝ => (y:UnitAddCircle)) ⁻¹' (wrappedImage a E) = S := by
    ext y
    rw [hpull]
    constructor
    · intro hy
      have hp := hy.2
      change (AddCircle.equivIoc (1:ℝ) left (y:UnitAddCircle) : ℝ) ∈ S at hp
      rwa [AddCircle.equivIoc_coe_of_mem hy.1] at hp
    · intro hy
      refine ⟨hSI hy,?_⟩
      change (AddCircle.equivIoc (1:ℝ) left (y:UnitAddCircle) : ℝ) ∈ S
      rwa [AddCircle.equivIoc_coe_of_mem (hSI hy)]
  refine ⟨hW,fun f => ?_⟩
  have hu :
      (∫ x in I, (wrappedImage a E).indicator f (x:UnitAddCircle)) =
        ∫ y in wrappedImage a E, f y := by
    rw [← integral_indicator hW]
    exact AddCircle.integral_preimage (1:ℝ) left ((wrappedImage a E).indicator f)
  have hcomp : (fun x : ℝ => (wrappedImage a E).indicator f (x:UnitAddCircle)) =
      ((fun x : ℝ => (x:UnitAddCircle)) ⁻¹' wrappedImage a E).indicator
        (fun x : ℝ => f (x:UnitAddCircle)) := by
    funext x
    by_cases hx : (x:UnitAddCircle) ∈ wrappedImage a E <;>
      simp [Set.indicator, hx]
  have hcoe : Measurable (fun x : ℝ => (x:UnitAddCircle)) := AddCircle.measurable_mk'
  rw [hcomp, setIntegral_indicator (hW.preimage hcoe), hpre] at hu
  calc
    _ = A⁻¹*(∫ x in S, f (x:UnitAddCircle)) := by
      simpa [Module.finrank_self, smul_eq_mul,S,A] using
        Measure.setIntegral_comp_smul_of_pos volume (fun x : ℝ => f (x:UnitAddCircle)) E hA
    _ = _ := by rw [hu]

theorem left_angular_mass_of_envelope
    (s : Finset ℕ) {D : ℕ} (hD : 0<D) {E : Set ℝ} (hE : MeasurableSet E)
    {l r : ℝ} (hsub : E ⊆ Set.Ioc l r)
    (hrows : ∀ a∈s, D≤a ∧ (a:ℝ)*(r-l)≤1)
    (w : ℕ → ℂ) (P : ℕ → UnitAddCircle → ℂ)
    (hP : ∀ a∈s, Continuous (P a))
    (G : UnitAddCircle → ℝ) (hG : Continuous G) (hG0 : ∀ y, 0≤G y)
    (hcap : ∀ a∈s, ∀ y, ‖P a y‖^2 ≤ G y) (K : ℝ)
    (hcnt : ∀ y : UnitAddCircle,
      (∑ a ∈ s, (wrappedImage a E).indicator (fun _ : UnitAddCircle => (1:ℝ)) y) ≤ K) :
    (∫ t in E, ‖∑ a ∈ s, w a * P a (((a:ℝ)*t : ℝ) : UnitAddCircle)‖^2) ≤
      (∑ a ∈ s, ‖w a‖^2) * ((D:ℝ)⁻¹*K) * (∫ y, G y) := by
  let W := ∑ a ∈ s, ‖w a‖^2
  let orbit (a : ℕ) (t : ℝ) : UnitAddCircle := (((a:ℝ)*t : ℝ) : UnitAddCircle)
  have horbit (a : ℕ) : Continuous (orbit a) :=
    (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_id)
  have integrate_cont {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f E := by
    exact ((hf.intervalIntegrable (μ := volume) l r).1).mono_set hsub
  have iP (a : ℕ) (ha : a∈s) :
      IntegrableOn (fun t => ‖P a (orbit a t)‖^2) E :=
    integrate_cont (((hP a ha).comp (horbit a)).norm.pow 2)
  have lower (t : ℝ) :
      ‖∑ a ∈ s, w a * P a (orbit a t)‖^2 ≤ W * ∑ a ∈ s, ‖P a (orbit a t)‖^2 := by
    have hnorm := norm_sum_le s (fun a => w a * P a (orbit a t))
    simp only [norm_mul] at hnorm
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (sum_mul_sq_le_sq_mul_sq s (fun a => ‖w a‖) (fun a => ‖P a (orbit a t)‖))
  have hint :
      (∫ t in E, ‖∑ a ∈ s, w a * P a (orbit a t)‖^2) ≤
        W * ∑ a ∈ s, (∫ t in E, ‖P a (orbit a t)‖^2) := by
    rw [← integral_finsetSum _ iP, ← integral_const_mul]
    apply integral_mono
    · exact integrate_cont ((continuous_finsetSum s fun a ha =>
        continuous_const.mul ((hP a ha).comp (horbit a))).norm.pow 2)
    · exact (integrable_finsetSum _ iP).const_mul W
    · exact lower
  have hGint : Integrable G :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace G)
  have bound :
      (∑ a ∈ s, (∫ t in E, ‖P a (orbit a t)‖^2)) ≤
        (D:ℝ)⁻¹ * ∑ a ∈ s, (∫ y in wrappedImage a E, G y) := by
    calc
      _ ≤ ∑ a ∈ s, (D:ℝ)⁻¹ * (∫ y in wrappedImage a E, G y) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hle,hwide⟩ := hrows a ha
        have hap : 0<a := hD.trans_le hle
        have hw := wrapped_change_of_variables a hap hE hsub hwide
        change (∫ t in E, ‖P a (((a:ℝ)*t : ℝ) : UnitAddCircle)‖^2) ≤ _
        rw [hw.2 (fun y => ‖P a y‖^2)]
        have hpint : Integrable (fun y => ‖P a y‖^2) :=
          ((hP a ha).norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hcmp := integral_mono hpint.integrableOn hGint.integrableOn (hcap a ha)
          (μ := volume.restrict (wrappedImage a E))
        have hD' : (0:ℝ)<D := by exact_mod_cast hD
        apply mul_le_mul (inv_anti₀ hD' (by exact_mod_cast hle)) hcmp
        · exact integral_nonneg (fun _ => sq_nonneg _)
        · positivity
      _ = _ := by rw [← mul_sum]
  have hcnt' := integral_of_bounded_overlap s (fun a => wrappedImage a E)
    (fun a ha => (wrapped_change_of_variables a (hD.trans_le (hrows a ha).1)
      hE hsub (hrows a ha).2).1)
    G hGint hG0 K hcnt
  have hh := bound.trans (mul_le_mul_of_nonneg_left hcnt' (by positivity : 0≤(D:ℝ)⁻¹))
  have hW : 0≤W := sum_nonneg fun _ _ => sq_nonneg _
  exact hint.trans (by simpa [W,mul_assoc] using mul_le_mul_of_nonneg_left hh hW)

noncomputable def prefixBlock (F : ℕ → UnitAddCircle → ℂ) (l r : ℕ)
    (y : UnitAddCircle) : ℂ := ∑ j ∈ Finset.Ico l r, F j y

noncomputable def dyadicEnvelope (F : ℕ → UnitAddCircle → ℂ) :
    ℕ → ℕ → UnitAddCircle → ℝ
  | 0, l, y => ‖prefixBlock F l (l+1) y‖^2
  | k+1, l, y =>
      dyadicEnvelope F k l y + dyadicEnvelope F k (l+2^k) y +
        ‖prefixBlock F l (l+2^(k+1)) y‖^2

theorem dyadicEnvelope_nonneg (F : ℕ → UnitAddCircle → ℂ) (k l : ℕ)
    (y : UnitAddCircle) : 0 ≤ dyadicEnvelope F k l y := by
  induction k generalizing l with
  | zero => exact sq_nonneg _
  | succ k ih =>
      exact add_nonneg (add_nonneg (ih l) (ih _)) (sq_nonneg _)

theorem dyadicEnvelope_continuous (F : ℕ → UnitAddCircle → ℂ)
    (hF : ∀ j, Continuous (F j)) (k l : ℕ) : Continuous (dyadicEnvelope F k l) := by
  have hb (l r : ℕ) : Continuous (fun y => ‖prefixBlock F l r y‖^2) :=
    (continuous_finsetSum _ fun j _ => hF j).norm.pow 2
  induction k generalizing l with
  | zero => exact hb l (l+1)
  | succ k ih => exact ((ih _).add (ih _)).add (hb _ _)

private theorem dyadicEnvelope_root (F : ℕ → UnitAddCircle → ℂ)
    (k l : ℕ) (y : UnitAddCircle) :
    ‖prefixBlock F l (l+2^k) y‖^2 ≤ dyadicEnvelope F k l y := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
      simp only [dyadicEnvelope]
      have h := add_nonneg (dyadicEnvelope_nonneg F k l y)
        (dyadicEnvelope_nonneg F k (l+2^k) y)
      linarith only [h]

theorem dyadicEnvelope_bounds_prefix (F : ℕ → UnitAddCircle → ℂ)
    (k l cut : ℕ) (hlo : l≤cut) (hhi : cut≤l+2^k) (y : UnitAddCircle) :
    ‖prefixBlock F l cut y‖^2 ≤ ((k:ℝ)+1) * dyadicEnvelope F k l y := by
  induction k generalizing l cut with
  | zero =>
      simp only [pow_zero] at hhi
      obtain h | h : cut=l ∨ cut=l+1 := by omega
      · subst cut
        simp [prefixBlock,dyadicEnvelope]
      · subst cut
        simp [dyadicEnvelope]
  | succ k ih =>
      let m := l+2^k
      let d := (k:ℝ)+1
      have hd : 0<d := by positivity
      have hend : l+2^(k+1) = m+2^k := by dsimp [m]; rw [pow_succ]; omega
      have hml : l ≤ m := Nat.le_add_right _ _
      have ht : (↑(k+1:ℕ):ℝ)+1 = d+1 := by push_cast [d]; rfl
      rw [ht]
      change _ ≤ (d+1)*(dyadicEnvelope F k l y+dyadicEnvelope F k m y+
        ‖prefixBlock F l (l+2^(k+1)) y‖^2)
      have hrest : dyadicEnvelope F k l y + dyadicEnvelope F k m y ≤
          dyadicEnvelope F k l y + dyadicEnvelope F k m y +
            ‖prefixBlock F l (l+2^(k+1)) y‖^2 := by
        linarith only [sq_nonneg ‖prefixBlock F l (l+2^(k+1)) y‖]
      by_cases h : cut ≤ m
      · have hprefix := ih l cut hlo h
        change ‖prefixBlock F l cut y‖^2 ≤ d*dyadicEnvelope F k l y at hprefix
        apply hprefix.trans
        calc
          _ ≤ (d+1)*dyadicEnvelope F k l y :=
            mul_le_mul_of_nonneg_right (by linarith) (dyadicEnvelope_nonneg F k l y)
          _ ≤ (d+1)*(dyadicEnvelope F k l y+dyadicEnvelope F k m y) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith only [dyadicEnvelope_nonneg F k m y]
          _ ≤ _ := mul_le_mul_of_nonneg_left hrest (by positivity)
      · have hmc : m ≤ cut := by omega
        rw [hend] at hhi
        have hsplit : prefixBlock F l cut y =
            prefixBlock F l m y+prefixBlock F m cut y := by
          unfold prefixBlock
          exact (Finset.sum_Ico_consecutive _ hml hmc).symm
        rw [hsplit]
        let a := prefixBlock F l m y
        let b := prefixBlock F m cut y
        change ‖a+b‖^2 ≤ _
        have hroot : ‖a‖^2 ≤ dyadicEnvelope F k l y := dyadicEnvelope_root F k l y
        have hr : ‖b‖^2 ≤ d*dyadicEnvelope F k m y := ih m cut hmc hhi
        have hsquare : d*‖a+b‖^2 ≤
            d*(d+1)*‖a‖^2+(d+1)*‖b‖^2 := by
          have htri := pow_le_pow_left₀ (norm_nonneg (a+b)) (norm_add_le a b) 2
          nlinarith only [mul_le_mul_of_nonneg_left htri hd.le,
            sq_nonneg (d*‖a‖-‖b‖)]
        have hbounded : d*‖a+b‖^2 ≤
            d*((d+1)*(dyadicEnvelope F k l y + dyadicEnvelope F k m y)) := by
          apply hsquare.trans
          have ha := mul_le_mul_of_nonneg_left hroot
            (show 0≤d*(d+1) by positivity)
          have hb := mul_le_mul_of_nonneg_left hr (show 0≤d+1 by positivity)
          nlinarith only [ha,hb]
        exact (le_of_mul_le_mul_left hbounded hd).trans
          (mul_le_mul_of_nonneg_left hrest (by positivity))

theorem dyadicEnvelope_integral
    (F : ℕ → UnitAddCircle → ℂ) (hF : ∀ j, Continuous (F j))
    (w : ℕ → ℝ)
    (parseval : ∀ l r, (∫ y, ‖prefixBlock F l r y‖^2) = ∑ j∈Finset.Ico l r, w j)
    (k l : ℕ) :
    (∫ y, dyadicEnvelope F k l y) =
      ((k:ℝ)+1)*(∑ j ∈ Finset.Ico l (l+2^k), w j) := by
  induction k generalizing l with
  | zero => simpa [dyadicEnvelope] using parseval l (l+1)
  | succ k ih =>
      let m := l+2^k
      let r := m+2^k
      have hmr : m ≤ r := Nat.le_add_right _ _
      have hlm : l ≤ m := Nat.le_add_right _ _
      have hr : l+2^(k+1)=r := by dsimp [r,m]; rw [pow_succ]; omega
      change (∫ y, (dyadicEnvelope F k l+dyadicEnvelope F k m) y+
        ‖prefixBlock F l (l+2^(k+1)) y‖^2) = _
      rw [hr]
      have hf l r : Integrable (fun y => ‖prefixBlock F l r y‖^2) :=
        ((continuous_finsetSum _ fun j _ => hF j).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi l : Integrable (dyadicEnvelope F k l) :=
        (dyadicEnvelope_continuous F hF k l).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add ((hi l).add (hi m)) (hf l r)]
      change (∫ y, dyadicEnvelope F k l y+dyadicEnvelope F k m y) +
        (∫ y, ‖prefixBlock F l r y‖^2) = _
      rw [integral_add (hi l) (hi m), ih l, ih m, parseval]
      change ((k:ℝ)+1)*(∑ j∈Finset.Ico l m, w j) +
        ((k:ℝ)+1)*(∑ j∈Finset.Ico m r, w j) + (∑ j∈Finset.Ico l r, w j) = _
      rw [← mul_add, Finset.sum_Ico_consecutive w hlm hmr]
      push_cast
      ring

noncomputable def circleRow (c : ℕ → ℂ) (j : ℕ) (y : UnitAddCircle) : ℂ :=
  c j * fourier (j:ℤ) y

theorem circleRow_continuous (c : ℕ → ℂ) (j : ℕ) : Continuous (circleRow c j) :=
  continuous_const.mul (fourier (j:ℤ)).continuous

private theorem mode_at_circle (j : ℕ) (x : ℝ) :
    fourier (j:ℤ) (x:UnitAddCircle) = DyadicMixedB4Fourier.mode (j:ℤ) x := by
  rw [fourier_coe_apply, DyadicMixedB4Fourier.mode, DyadicMixedB4Fourier.frequency]
  push_cast
  congr 1
  ring

private theorem filter_range_Ico (l r : ℕ) :
    (Finset.range r).filter (fun j => j ∈ Finset.Ico l r) = Finset.Ico l r := by
  ext j
  simp only [mem_filter,mem_range,mem_Ico]
  omega

theorem circleRow_parseval (c : ℕ → ℂ) (l r : ℕ) :
    (∫ y, ‖prefixBlock (circleRow c) l r y‖^2) = ∑ j∈Finset.Ico l r, ‖c j‖^2 := by
  let padded (j : ℕ) : ℂ := if j∈Finset.Ico l r then c j else 0
  have modeeq (t : ℝ) :
      (∑ j∈Finset.range r, padded j * DyadicMixedB4Fourier.mode (j:ℤ) t) =
        prefixBlock (circleRow c) l r (t:UnitAddCircle) := by
    simp only [padded,ite_mul,zero_mul,← Finset.sum_filter,filter_range_Ico,
      prefixBlock,circleRow,mode_at_circle]
  have energy :
      (∑ j∈Finset.range r, ‖padded j‖^2) = ∑ j∈Finset.Ico l r, ‖c j‖^2 := by
    calc
      _ = ∑ j∈Finset.range r, if j∈Finset.Ico l r then ‖c j‖^2 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j∈Finset.Ico l r
        · simp only [padded,ite_eq_left h]
        · simp only [padded,ite_eq_right h,norm_zero,zero_pow (by decide : 2≠0)]
      _ = _ := by rw [← Finset.sum_filter,filter_range_Ico]
  have h := DyadicMixedB4Fourier.parseval_real r padded
  rw [energy] at h
  simp_rw [modeeq] at h
  calc
    _ = ∫ x in (0:ℝ)..1, ‖prefixBlock (circleRow c) l r (x:UnitAddCircle)‖^2 := by
      simpa only [zero_add] using (UnitAddCircle.intervalIntegral_preimage 0
        (fun y => ‖prefixBlock (circleRow c) l r y‖^2)).symm
    _ = _ := h

theorem prime_row_prefix_envelope (c : ℕ → ℂ) (k : ℕ) :
    ∃ G : UnitAddCircle → ℝ,
      Continuous G ∧ (∀ y, 0≤G y) ∧
      (∀ cut≤2^k, ∀ y, ‖∑ j∈Finset.range cut, c j*fourier (j:ℤ) y‖^2 ≤ G y) ∧
      (∫ y, G y) = ((k:ℝ)+1)^2*(∑ j∈Finset.range (2^k), ‖c j‖^2) := by
  let F := circleRow c
  let G := fun y => ((k:ℝ)+1)*dyadicEnvelope F k 0 y
  refine ⟨G,continuous_const.mul (dyadicEnvelope_continuous F (circleRow_continuous c) k 0),
    fun y => mul_nonneg (by positivity) (dyadicEnvelope_nonneg F k 0 y),?_,?_⟩
  · intro cut hcut y
    simpa only [prefixBlock, F,circleRow,Nat.Ico_zero_eq_range,G] using
      (dyadicEnvelope_bounds_prefix F k 0 cut (Nat.zero_le _) (by simpa using hcut) y)
  · unfold G
    rw [integral_const_mul,
      dyadicEnvelope_integral F (circleRow_continuous c) _ (circleRow_parseval c)]
    simp only [zero_add,Nat.Ico_zero_eq_range]
    ring

theorem wrapped_overlap_from_witness_bound
    (s : Finset ℕ) {D : ℕ} {H α K : ℝ} (hH : 0<H) {E : Set ℝ}
    (hscale : ∀ a∈s, D≤a ∧ a≤2*D)
    (hclose : ∀ x∈E, |α-x|≤1/H)
    (witness_bound : ∀ (t : Finset ℕ) (y : ℝ),
      (∀ a∈t, D≤a ∧ a≤2*D ∧ ∃ z : ℤ, |(a:ℝ)*α-y-z|≤2*(D:ℝ)/H) →
      (t.card:ℝ) ≤ K) (y : UnitAddCircle) :
    (∑ a∈s, (wrappedImage a E).indicator (fun _ : UnitAddCircle => (1:ℝ)) y) ≤ K := by
  classical
  let t := s.filter (fun a => y∈wrappedImage a E)
  let v : ℝ := AddCircle.equivIoc (1:ℝ) 0 y
  have hv : (v:UnitAddCircle) = y := AddCircle.coe_equivIoc
  have h (a : ℕ) (ha : a∈t) :
      D≤a ∧ a≤2*D ∧ ∃ z : ℤ, |(a:ℝ)*α-v-z|≤2*(D:ℝ)/H := by
    obtain ⟨hs,hy⟩ := Finset.mem_filter.mp ha
    obtain ⟨x,hx,hxy⟩ := hy
    have hxy' : (((a:ℝ)*x:ℝ):UnitAddCircle) = y := hxy
    have hzero : (((a:ℝ)*x-v:ℝ):UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub,hxy',hv,sub_self]
    obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (p:=(1:ℝ))).mp hzero
    have hz' : (a:ℝ)*x = v+z := by
      change z • (1:ℝ) = (a:ℝ)*x-v at hz
      rw [zsmul_eq_mul,mul_one] at hz
      linarith
    obtain ⟨hD,haD⟩ := hscale a hs
    exact ⟨hD,haD,overlap_witness_of_interval hH haD (hclose x hx) ⟨z,hz'⟩⟩
  have hb := witness_bound t v h
  simpa only [Set.indicator, ← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one,t]
    using hb

theorem left_prime_row_angular_mass
    (s : Finset ℕ) {D : ℕ} (hD : 0<D) {E : Set ℝ} (hE : MeasurableSet E)
    {l r : ℝ} (hsub : E ⊆ Set.Ioc l r)
    (hrows : ∀ a∈s, D≤a ∧ (a:ℝ)*(r-l)≤1)
    (w c : ℕ→ℂ) (cut : ℕ→ℕ) (k : ℕ)
    (hcut : ∀ a∈s, cut a≤2^k) (K : ℝ)
    (hcnt : ∀ y : UnitAddCircle,
      (∑ a∈s, (wrappedImage a E).indicator (fun _ : UnitAddCircle => (1:ℝ)) y) ≤ K) :
    (∫ t in E, ‖∑ a ∈ s, w a * (∑ j∈Finset.range (cut a),
      c j*DyadicMixedB4Fourier.mode (j:ℤ) ((a:ℝ)*t))‖^2) ≤
      (∑ a∈s, ‖w a‖^2) * ((D:ℝ)⁻¹*K) *
        (((k:ℝ)+1)^2*(∑ j∈Finset.range (2^k), ‖c j‖^2)) := by
  let P (a : ℕ) (y : UnitAddCircle) := ∑ j∈Finset.range (cut a), c j*fourier (j:ℤ) y
  obtain ⟨G,hG,hG0,hP,henergy⟩ := prime_row_prefix_envelope c k
  have hcont : ∀ a∈s, Continuous (P a) := by
    intro a _
    exact continuous_finsetSum _ (fun j _ => (circleRow_continuous c j))
  have hcap : ∀ a∈s, ∀ y, ‖P a y‖^2 ≤ G y := by
    intro a ha y
    exact hP (cut a) (hcut a ha) y
  have h := left_angular_mass_of_envelope s hD hE hsub hrows w P hcont G hG hG0 hcap K hcnt
  rw [henergy] at h
  simpa only [P,mode_at_circle] using h

theorem left_prime_row_angular_mass_scaled
    (s : Finset ℕ) {D N : ℕ} (hD : 0<D) {E : Set ℝ} (hE : MeasurableSet E)
    {l r : ℝ} (hsub : E ⊆ Set.Ioc l r)
    (hrows : ∀ a∈s, D≤a ∧ (a:ℝ)*(r-l)≤1)
    (w c : ℕ→ℂ) (cut : ℕ→ℕ) (k : ℕ)
    (hcut : ∀ a∈s, cut a≤2^k) (hsize : s.card ≤ 2*D) (hrowscale : D*2^k ≤ 4*N)
    {W V C R : ℝ} (hC : 0≤C) (hR : 0<R)
    (hw : ∀ a∈s, ‖w a‖ ≤ W) (hv : ∀ j<2^k, ‖c j‖ ≤ V)
    (hcnt : ∀ y : UnitAddCircle,
      (∑ a∈s, (wrappedImage a E).indicator (fun _ : UnitAddCircle => (1:ℝ)) y) ≤ C*D/R) :
    (∫ t in E, ‖∑ a ∈ s, w a * (∑ j∈Finset.range (cut a),
      c j*DyadicMixedB4Fourier.mode (j:ℤ) ((a:ℝ)*t))‖^2) ≤
      8*C*(N:ℝ)/R*(((k:ℝ)+1)^2*W^2*V^2) := by
  have h := left_prime_row_angular_mass s hD hE hsub hrows w c cut k hcut (C*D/R) hcnt
  have hw2 : (∑ a∈s, ‖w a‖^2) ≤ 2*(D:ℝ)*W^2 := by
    calc
      _ ≤ ∑ _a ∈ s, W^2 := by
        exact sum_le_sum fun a ha => pow_le_pow_left₀ (norm_nonneg _) (hw a ha) 2
      _ = (s.card:ℝ)*W^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (sq_nonneg _)
  have hv2 : (∑ j∈Finset.range (2^k), ‖c j‖^2) ≤ ((2^k:ℕ):ℝ)*V^2 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (2^k), V^2 := by
        exact sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hv j (mem_range.mp hj)) 2
      _ = _ := by simp
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hDN : (D:ℝ)*((2^k:ℕ):ℝ) ≤ 4*(N:ℝ) := by exact_mod_cast hrowscale
  apply h.trans
  calc
    _ ≤ (2*(D:ℝ)*W^2)*((D:ℝ)⁻¹*(C*(D:ℝ)/R))*
      (((k:ℝ)+1)^2*(((2^k:ℕ):ℝ)*V^2)) := by
      gcongr
    _ = (2*C/R*(((k:ℝ)+1)^2*W^2*V^2))*((D:ℝ)*((2^k:ℕ):ℝ)) := by
      field_simp [hD'.ne',hR.ne']
    _ ≤ (2*C/R*(((k:ℝ)+1)^2*W^2*V^2))*(4*(N:ℝ)) :=
      mul_le_mul_of_nonneg_left hDN (by positivity)
    _ = _ := by ring

open TypeTwoDiagonal GoldbachTransitionSquare

/- Row decomposition and the logarithmic estimate adapted from Qmhou, goldbach-proofs PR 4211, Apache-2.0. -/

private theorem range_to_positive (n : ℕ) (f : ℕ → ℂ) (hz : f 0 = 0) :
    ∑ m ∈ range (n+1), f m = ∑ m ∈ Icc 1 n, f m := by
  symm
  apply sum_subset
  · intro i hi
    exact mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
  · intro i hi ho
    have h := mem_range.mp hi
    have : i = 0 := by simp only [mem_Icc,not_and] at ho; omega
    simpa [this] using hz

private theorem mangoldt_band_rows (n U L B : ℕ) (hB : B ≤ n) (t : ℝ) :
    fourierSum n (band U L B ArithmeticFunction.vonMangoldt) t =
      ∑ a ∈ Ioc L B, (lowMoebiusWeight U a : ℂ) *
        ∑ j ∈ range (n/a+1), (if U < j ∧ j ≤ n then
          ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) else 0) *
          DyadicMixedB4Fourier.mode (j:ℤ) ((a:ℝ)*t) := by
  classical
  let signal (j : ℕ) : ℂ := if U < j ∧ j ≤ n then (ArithmeticFunction.vonMangoldt j : ℝ) else 0
  let term (a j : ℕ) : ℂ := if L < a ∧ a ≤ B then
    (lowMoebiusWeight U a : ℂ)* (signal j * DyadicMixedB4Fourier.mode (j:ℤ) ((a:ℝ)*t)) else 0
  unfold fourierSum
  rw [range_to_positive _ _ (by simp [band])]
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, term a (m/a) := by
      apply sum_congr rfl
      intro m hm
      simp only [band, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
      apply sum_congr rfl
      intro a ha
      have hmn := (mem_Icc.mp hm).2
      have hj := (Nat.div_le_self m a).trans hmn
      have prod := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
      have phaseEq : GoldbachTransitionSquare.phase ((m:ℝ)*t) =
          DyadicMixedB4Fourier.mode ((m/a:ℕ):ℤ) ((a:ℝ)*t) := by
        unfold GoldbachTransitionSquare.phase DyadicMixedB4Fourier.mode DyadicMixedB4Fourier.frequency
        congr 1
        have eqr : (a:ℂ)*((m/a:ℕ):ℂ) = (m:ℂ) := by exact_mod_cast prod
        generalize m/a = j at eqr ⊢
        push_cast
        rw [←eqr]
        ring
      simp only [term,signal,phaseEq]
      split_ifs <;> simp_all [mul_assoc]
    _ = ∑ a ∈ Icc 1 n, ∑ j ∈ Icc 1 (n/a), term a j := finite_divisor_hyperbola n term
    _ = ∑ a ∈ Ioc L B, ∑ j ∈ Icc 1 (n/a), term a j := by
      symm
      apply sum_subset
      · intro a ha
        obtain ⟨h1,h2⟩ := mem_Ioc.mp ha
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intro a ha ho
        simp only [mem_Ioc] at ho
        simp [term,ho]
    _ = _ := by
      refine sum_congr rfl fun a ha => ?_
      rw [range_to_positive _ _ (by simp), Finset.mul_sum]
      simp [term,mem_Ioc.mp ha,signal]

private theorem dyadic_band_sum {L B : ℕ} (w : ℕ → ℂ) :
    ∑ a ∈ Ioc L B, w a =
    ∑ i ∈ range (Nat.log 2 B+1), ∑ a ∈ (Ioc L B).filter (fun a => Nat.log 2 a = i), w a := by
  symm
  apply sum_fiberwise_of_maps_to
  intro a ha
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Ioc.mp ha).2))

private theorem dyadic_band_size (L B i : ℕ) :
    ((Ioc L B).filter (fun a => Nat.log 2 a = i)).card ≤ 2*2^i := by
  calc
    _ ≤ (range (2*2^i)).card := by
      apply card_le_card
      intro a ha
      obtain ⟨_, hi⟩ := mem_filter.mp ha
      apply mem_range.mpr
      simpa [←hi,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) a
    _ = _ := card_range _

private theorem mixed_log_est (n : ℕ) (hn : 2 ≤ n) : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log n := by
  have hb := Real.natLog_le_logb (n + 2) 2
  rw [Real.logb] at hb
  push_cast at hb
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have square : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have logarithm := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) square
  rw [Real.log_pow] at logarithm
  norm_num at logarithm
  have divided := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hb
  have multiplied := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 (n + 2)) : (0 : ℝ) ≤ _)
  linarith only [logarithm, divided, multiplied]


noncomputable def firstBandStripe (n i : ℕ) : Finset ℕ :=
  (Finset.Ioc (cutoffU n) (cutoffL n)).filter (fun a => Nat.log 2 a = i)

theorem firstBandStripe_geometry {n i a : ℕ} (ha : a∈firstBandStripe n i) :
    2^i ≤ a ∧ a ≤ 2*2^i ∧
      (n:ℝ)^(1/16:ℝ) < 2*((2^i:ℕ):ℝ) ∧
      ((2^i:ℕ):ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
  obtain ⟨hin,hi⟩ := Finset.mem_filter.mp ha
  obtain ⟨hU,hL⟩ := Finset.mem_Ioc.mp hin
  have hlow : 2^i ≤ a := by
    rw [←hi]
    exact Nat.pow_log_le_self 2 (by omega)
  have hhigh : a ≤ 2*2^i := by
    apply le_of_lt
    simpa [←hi,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) a
  have hQ : (n:ℝ)^(1/16:ℝ) < (a:ℝ) := by
    have hstep := Nat.lt_floor_add_one ((n:ℝ)^(1/16:ℝ))
    have hcast : (cutoffU n:ℝ)+1 ≤ (a:ℝ) := by
      exact_mod_cast (show cutoffU n+1≤a by omega)
    exact hstep.trans_le hcast
  refine ⟨hlow,hhigh,hQ.trans_le (by exact_mod_cast hhigh),?_⟩
  calc
    _ ≤ (cutoffL n:ℝ) := by exact_mod_cast hlow.trans hL
    _ ≤ _ := Nat.floor_le (by positivity)

private theorem cutoffL_le (n : ℕ) (hn : 1 ≤ n) : cutoffL n ≤ n := by
  unfold cutoffL
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (by norm_num : (1/4:ℝ)≤1)).trans_eq (Real.rpow_one _)

theorem firstBand_angular_mass_before_absorption
    (n : ℕ) (hn : 2≤n) {E : Set ℝ} (hE : MeasurableSet E) {l r : ℝ}
    (hsub : E ⊆ Set.Ioc l r) (hlr : l≤r)
    (hlen : (cutoffL n:ℝ)*(r-l) ≤ 1)
    {C R W : ℝ} (hC : 0≤C) (hR : 0<R)
    (hw : ∀ a∈Finset.Ioc (cutoffU n) (cutoffL n), ‖(lowMoebiusWeight (cutoffU n) a:ℂ)‖ ≤ W)
    (hcnt : ∀ i < Nat.log 2 (cutoffL n)+1, ∀ y : UnitAddCircle,
        ∑ a∈firstBandStripe n i, (wrappedImage a E).indicator (fun _ : UnitAddCircle => (1:ℝ)) y ≤
          C*((2^i:ℕ):ℝ)/R) :
    (∫ t in E, ‖fourierSum n (band (cutoffU n) (cutoffU n) (cutoffL n)
      ArithmeticFunction.vonMangoldt) t‖^2) ≤
      (8*C*(n:ℝ)/R)*(((Nat.log 2 (n+2):ℝ)+2)^4*W^2*(Real.log n)^2) := by
  let U := cutoffU n
  let P := cutoffL n
  let ind := Finset.range (Nat.log 2 P+1)
  let L := (Nat.log 2 (n+2):ℝ)+2
  let w : ℕ→ℂ := fun a => (lowMoebiusWeight U a:ℝ)
  let c : ℕ→ℂ := fun j => if U<j ∧ j≤n then (ArithmeticFunction.vonMangoldt j:ℝ) else 0
  let cut : ℕ→ℕ := fun a => n/a+1
  let entry (a : ℕ) (t : ℝ) := w a *
    (∑ j∈Finset.range (cut a), c j*DyadicMixedB4Fourier.mode (j:ℤ) ((a:ℝ)*t))
  let row (i : ℕ) (t : ℝ) := ∑ a∈firstBandStripe n i, entry a t
  let B : ℝ := 8*C*(n:ℝ)/R*(L^2*W^2*(Real.log n)^2)
  have hp : P≤n := cutoffL_le n (by omega)
  have hL : 0≤L := by positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have memrow (i a : ℕ) (ha : a∈firstBandStripe n i) :
      a∈Finset.Ioc U P ∧ 2^i≤a := by
    obtain ⟨hin,hl⟩ := Finset.mem_filter.mp ha
    have hpos := (Finset.mem_Ioc.mp hin).1
    refine ⟨hin,?_⟩
    rw [←hl]
    exact Nat.pow_log_le_self _ (by omega)
  have hc (j : ℕ) : ‖c j‖ ≤ Real.log n := by
    unfold c
    by_cases hj : U<j ∧ j≤n
    · rw [ite_eq_left hj,Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0<j by omega)) (by exact_mod_cast hj.2))
    · simp only [ite_eq_right hj,norm_zero]
      exact Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have hrow (i : ℕ) (hi : i∈ind) : (∫ t in E, ‖row i t‖^2) ≤ B := by
    let s := firstBandStripe n i
    let D := 2^i
    by_cases hempty : s=∅
    · change (∫ t in E, ‖∑ a∈s, entry a t‖^2) ≤ _
      simp [hempty,hB]
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hd : 0<D := by dsimp [D]; positivity
    have hDa : D≤a := (memrow i a ha).2
    have hDn : D≤n := hDa.trans ((Finset.mem_Ioc.mp (memrow i a ha).1).2.trans hp)
    let k := Nat.log 2 (n/D+1)+1
    have hnk : n/D+1 ≤ 2^k :=
      (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
    have hk2 : 2^k≤2*(n/D+1) := by
      dsimp [k]
      rw [pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero (n/D)))
    have hDk : D*2^k≤4*n := by
      calc
        _ ≤ D*(2*(n/D+1)) := Nat.mul_le_mul_left _ hk2
        _ = 2*((n/D)*D)+2*D := by ring
        _ ≤ _ := by have := Nat.div_mul_le_self n D; omega
    have hkl : (k:ℝ)+1≤L := by
      have hnlog := Nat.log_mono_right (b:=2)
        (show n/D+1≤n+2 by have := Nat.div_le_self n D; omega)
      have hreal : (Nat.log 2 (n/D+1):ℝ) ≤ (Nat.log 2 (n+2):ℝ) := by
        exact_mod_cast hnlog
      dsimp [k,L]
      push_cast
      linarith only [hreal]
    have hrow' := left_prime_row_angular_mass_scaled s hd hE hsub
      (fun b hb => ⟨(memrow i b hb).2,
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.mem_Ioc.mp (memrow i b hb).1).2)
          (sub_nonneg.mpr hlr)).trans hlen⟩)
      w c cut k
      (fun b hb => (Nat.succ_le_succ (Nat.div_le_div_left (memrow i b hb).2 hd)).trans hnk)
      (dyadic_band_size U P i) hDk hC hR
      (fun b hb => hw b (memrow i b hb).1)
      (fun j _ => hc j) (hcnt i (Finset.mem_range.mp hi))
    apply hrow'.trans
    dsimp only [B]
    gcongr
  have hs (t : ℝ) :
      fourierSum n (band U U P ArithmeticFunction.vonMangoldt) t = ∑ i∈ind, row i t := by
    rw [mangoldt_band_rows _ _ _ _ hp, dyadic_band_sum]
    rfl
  have row_cont (i : ℕ) : Continuous (row i) := by
    exact continuous_finsetSum _ (fun a _ =>
      continuous_const.mul (continuous_finsetSum _ (fun j _ =>
        continuous_const.mul ((DyadicMixedB4Fourier.continuous_mode (j:ℤ)).comp
          (continuous_const.mul continuous_id)))))
  have energy_int {f : ℝ→ℝ} (hf : Continuous f) : IntegrableOn f E :=
    ((hf.intervalIntegrable (μ:=volume) l r).1).mono_set hsub
  have principal :
      (∫ t in E, ‖∑ i∈ind, row i t‖^2) ≤
        (ind.card:ℝ)*∑ i∈ind, (∫ t in E, ‖row i t‖^2) := by
    have vi (i : ℕ) (_ : i∈ind) : IntegrableOn (fun t : ℝ => ‖row i t‖^2) E :=
      energy_int ((row_cont i).norm.pow 2)
    rw [← integral_finsetSum _ vi, ← integral_const_mul]
    apply integral_mono
    · exact energy_int ((continuous_finsetSum _ (fun i _ => row_cont i)).norm.pow 2)
    · exact (integrable_finsetSum _ vi).const_mul _
    · intro t
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ind (fun i => row i t)) 2
      apply hh.trans
      simpa using (sum_mul_sq_le_sq_mul_sq ind (fun _ => (1:ℝ)) (fun i => ‖row i t‖))
  have hcard : (ind.card:ℝ) ≤ L := by
    have hstep := Nat.log_mono_right (b:=2) (show P≤n+2 from hp.trans (by omega))
    have hr : (Nat.log 2 P:ℝ) ≤ (Nat.log 2 (n+2):ℝ) := by exact_mod_cast hstep
    dsimp [ind,L]
    simp only [Finset.card_range,Nat.cast_add,Nat.cast_one]
    linarith only [hr]
  have hsum : (∑ i∈ind, (∫ t in E, ‖row i t‖^2)) ≤ (ind.card:ℝ)*B := by
    calc
      _ ≤ ∑ _i∈ind, B := sum_le_sum hrow
      _ = _ := by simp
  change (∫ t in E, ‖fourierSum n (band U U P ArithmeticFunction.vonMangoldt) t‖^2) ≤ _
  simp_rw [hs]
  apply principal.trans
  calc
    _ ≤ (ind.card:ℝ)*((ind.card:ℝ)*B) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ ≤ L*(L*B) := by gcongr
    _ = _ := by dsimp [B,L]; ring

theorem firstBand_angular_mass
    : ∃ A : ℝ, 0<A ∧ ∀ (n : ℕ), 2≤n → ∀ (E : Set ℝ), MeasurableSet E →
      ∀ l r : ℝ, E ⊆ Set.Ioc l r → l≤r → (cutoffL n:ℝ)*(r-l) ≤ 1 →
      ∀ C R : ℝ, 0≤C → 0<R →
      (∀ i < Nat.log 2 (cutoffL n)+1, ∀ y : UnitAddCircle,
        ∑ a∈firstBandStripe n i, (wrappedImage a E).indicator (fun _ : UnitAddCircle => (1:ℝ)) y ≤
          C*((2^i:ℕ):ℝ)/R) →
      (∫ t in E, ‖fourierSum n (band (cutoffU n) (cutoffU n) (cutoffL n)
        ArithmeticFunction.vonMangoldt) t‖^2) ≤
        A*C*(n:ℝ)^(1+1/10000:ℝ)/R := by
  obtain ⟨D,hD,hd⟩ := divisorPower 100000 (by decide)
  let e : ℝ := 1/100000
  let W : ℝ := D^e
  let L : ℝ := 400002
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hW : 0<W := Real.rpow_pos_of_pos hD0 e
  have hL : 0<L := by norm_num [L]
  refine ⟨8*L^6*W^2,by positivity,?_⟩
  intro n hn E hE l r hsub hlr hlen C R hC hR hcnt
  let X := (n:ℝ)^e
  have hn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hX : 1≤X := Real.one_le_rpow hn' (by norm_num [e])
  have hlog : Real.log n ≤ 100000*X := by
    refine (Real.log_le_rpow_div (x:=(n:ℝ)) (Nat.cast_nonneg _) (by norm_num [e] : 0<e)).trans_eq ?_
    dsimp [X,e]
    ring
  have weight (a : ℕ) (ha : a∈Finset.Ioc (cutoffU n) (cutoffL n)) :
      ‖(lowMoebiusWeight (cutoffU n) a:ℂ)‖ ≤ W*X := by
    have ha0 : 0<a := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ha).1
    have han : a≤n := (Finset.mem_Ioc.mp ha).2.trans (cutoffL_le n (by omega))
    have hreal : (a:ℝ)≤n := by exact_mod_cast han
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply (abs_lowMoebiusWeight_le _ _).trans
    have hpow := (hd a ha0).trans (mul_le_mul_of_nonneg_left hreal hD0.le)
    have hx := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg a.divisors.card) 100000) hpow
      (show 0≤e by norm_num [e])
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      Real.mul_rpow hD0.le (Nat.cast_nonneg n)] at hx
    simpa [e,W,X] using hx
  have hmass := firstBand_angular_mass_before_absorption n hn hE hsub hlr hlen hC hR weight hcnt
  have hrow : (Nat.log 2 (n+2):ℝ)+2≤L*X := by
    have hb := mixed_log_est n hn
    dsimp [L]
    linarith only [hlog,hb,hX]
  have hvl : Real.log n ≤ L*X := by dsimp [L]; linarith only [hlog,hX]
  apply hmass.trans
  calc
    _ ≤ (8*C*(n:ℝ)/R)*((L*X)^4*(W*X)^2*(L*X)^2) := by
      gcongr
    _ = (8*L^6*W^2)*C*((n:ℝ)*X^8)/R := by ring
    _ ≤ _ := by
      gcongr
      have hn0 : (0:ℝ)<n := lt_of_lt_of_le zero_lt_one hn'
      have hx8 : X^8 = (n:ℝ)^(e*8) := by
        dsimp [X]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        norm_num
      calc
        _ = (n:ℝ)^(1+e*8) := by rw [hx8,Real.rpow_add hn0,Real.rpow_one]
        _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le hn'
          norm_num [e]

noncomputable def localOverlapRadius (N : ℕ) : ℕ := ⌊(N:ℝ)^(1/38:ℝ)⌋₊

private theorem grid_power_lower {N : ℕ} (hN : 2^64≤N)
    {u v : ℝ} (hv : 0≤v) (hu : u≤64*v) : (2:ℝ)^u ≤ (N:ℝ)^v := by
  have hn : (2:ℝ)^64 ≤ (N:ℝ) := by exact_mod_cast hN
  calc
    _ ≤ (2:ℝ)^(64*v) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
    _ = ((2:ℝ)^64)^v := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hn hv

private theorem grid_arithmetic {N n M : ℕ} (hN : 2^64≤N)
    (hn : N≤n) (hnMax : n≤3*N) (hM : 4*Real.sqrt (N:ℝ) ≤ (M:ℝ)) :
    2≤n ∧ (0:ℝ)<M ∧ (0:ℝ)<localOverlapRadius N ∧ (cutoffL n:ℝ)≤M ∧
      ∀ i a : ℕ, a∈firstBandStripe n i →
        (localOverlapRadius N:ℝ)≤((2^i:ℕ):ℝ) ∧
        (((2^i:ℕ):ℝ)^2)≤(M:ℝ) ∧
        5*((2^i:ℕ):ℝ)*(localOverlapRadius N:ℝ)<(M:ℝ) := by
  let P := (N:ℝ)^(1/4:ℝ)
  let R : ℝ := localOverlapRadius N
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : (0:ℝ)<N := zero_lt_one.trans_le hN1
  have hR1 : 1≤localOverlapRadius N := by
    apply Nat.le_floor
    norm_cast
    exact Real.one_le_rpow hN1 (by norm_num)
  have hR0 : 0<R := Nat.cast_pos.mpr (show 0<localOverlapRadius N by omega)
  have hRle : R≤(N:ℝ)^(1/38:ℝ) := Nat.floor_le (by positivity)
  have hsqrt : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hN0
  have hM0 : (0:ℝ)<M := (mul_pos (by norm_num : (0:ℝ)<4) hsqrt).trans_le hM
  have hp2 : P^2 = Real.sqrt (N:ℝ) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, Real.sqrt_eq_rpow]
    norm_num
  have hp : P≤Real.sqrt (N:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h2R : 2*R≤(N:ℝ)^(1/16:ℝ) := by
    have hh := grid_power_lower hN (v:=1/16-1/38) (u:=1) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hh
    calc
      _ ≤ 2*((N:ℝ)^(1/38:ℝ)) := by gcongr
      _ ≤ (N:ℝ)^(1/16-1/38:ℝ)*(N:ℝ)^(1/38:ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num
  have h8R : 8*R≤P := by
    have hh := grid_power_lower hN (v:=1/4-1/38) (u:=3) (by norm_num) (by norm_num)
    have hh' : (8:ℝ)≤(N:ℝ)^(1/4-1/38:ℝ) := by
      have he : (2:ℝ)^(3:ℝ)=8 :=
        (Real.rpow_natCast (2:ℝ) 3).trans (by norm_num)
      rwa [he] at hh
    calc
      _ ≤ 8*((N:ℝ)^(1/38:ℝ)) := by gcongr
      _ ≤ (N:ℝ)^(1/4-1/38:ℝ)*(N:ℝ)^(1/38:ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num [P]
  have hThree : (3:ℝ)^(1/4:ℝ)≤2 := by
    have t := Real.rpow_le_rpow (by norm_num : 0≤(3:ℝ)) (by norm_num : (3:ℝ)≤(2:ℝ)^4)
      (by norm_num : 0≤(1/4:ℝ))
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at t
    norm_num at t
    exact t
  have hnP : (n:ℝ)^(1/4:ℝ)≤2*P := by
    calc
      _ ≤ (3*(N:ℝ))^(1/4:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnMax) (by norm_num)
      _ = (3:ℝ)^(1/4:ℝ)*P :=
        Real.mul_rpow (by norm_num : (0:ℝ)≤3) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hThree (by positivity)
  have hcut : (cutoffL n:ℝ)≤M := by
    calc
      _ ≤ (n:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
      _ ≤ 2*P := hnP
      _ ≤ 4*Real.sqrt (N:ℝ) := by linarith only [hp,hsqrt]
      _ ≤ _ := hM
  refine ⟨by omega,hM0,hR0,hcut,?_⟩
  intro i a ha
  let D : ℝ := (2^i:ℕ)
  obtain ⟨_,_,hDlo,hDhi⟩ := firstBandStripe_geometry ha
  have hDle : D≤2*P := hDhi.trans hnP
  have hlo : R≤D := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg N)
      (by exact_mod_cast hn : (N:ℝ)≤n) (by norm_num : 0≤(1/16:ℝ))
    linarith only [h2R,h,hDlo]
  have hD0 : 0≤D := by positivity
  have hP0 : 0≤P := by positivity
  refine ⟨hlo,?_,?_⟩
  · calc
      D^2 ≤ (2*P)^2 := pow_le_pow_left₀ hD0 hDle _
      _ = 4*Real.sqrt (N:ℝ) := by rw [mul_pow,hp2]; norm_num
      _ ≤ _ := hM
  · calc
      5*D*R ≤ 5*(2*P)*(P/8) := by
        gcongr
        linarith only [h8R]
      _ = (5/4:ℝ)*Real.sqrt (N:ℝ) := by rw [←hp2]; ring
      _ < 4*Real.sqrt (N:ℝ) := by nlinarith only [hsqrt]
      _ ≤ _ := hM

theorem firstBand_angular_mass_rational_cell :
    ∃ A : ℝ, 0<A ∧ ∀ (N n M : ℕ), 2^64≤N → N≤n → n≤3*N →
      4*Real.sqrt (N:ℝ)≤(M:ℝ) →
      ∀ (E : Set ℝ), MeasurableSet E → ∀ l u : ℝ, E ⊆ Set.Ioc l u →
      u-l≤1/(M:ℝ) →
      ∀ (p : ℤ) (q : ℕ) (β S : ℝ), 0<q → Int.gcd (q:ℤ) p = 1 →
        ((p:ℝ)/q+β)∈Set.Icc l u → 0<S →
        ((S=(localOverlapRadius N:ℝ) ∧ S≤(q:ℝ) ∧ (q:ℝ)*S≤(M:ℝ) ∧
            (q:ℝ)*(M:ℝ)*|β|≤S) ∨
          (S≤(localOverlapRadius N:ℝ) ∧ (q:ℝ)≤S ∧ (q:ℝ)*(M:ℝ)*|β|≤S ∧
            S/2≤(q:ℝ)*max 1 ((M:ℝ)*|β|))) →
      (∫ t in E, ‖fourierSum n (band (cutoffU n) (cutoffU n) (cutoffL n)
        ArithmeticFunction.vonMangoldt) t‖^2) ≤
        A*(N:ℝ)^(1+1/10000:ℝ)/S := by
  obtain ⟨A,hA,hmass⟩ := firstBand_angular_mass
  refine ⟨9*26*A,by positivity,?_⟩
  intro N n M hN hn hmax hgrid E hE l u hsub hwidth p q β S hq hcop ha hS hcase
  obtain ⟨hn2,hM,hR,hcut,hstripe⟩ := grid_arithmetic hN hn hmax hgrid
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hlen : (cutoffL n:ℝ)*(u-l)≤1 := by
    calc
      _ ≤ (M:ℝ)*(1/(M:ℝ)) :=
        mul_le_mul hcut hwidth (sub_nonneg.mpr (ha.1.trans ha.2)) hM.le
      _ = 1 := by field_simp
  have hclose (x : ℝ) (hx : x∈E) : |((p:ℝ)/q+β)-x|≤1/(M:ℝ) := by
    obtain ⟨hleft,hright⟩ := hsub hx
    exact (abs_le.mpr ⟨by linarith only [ha.1,hright],by linarith only [ha.2,hleft]⟩ :
        |((p:ℝ)/q+β)-x|≤u-l).trans hwidth
  have hcnt (i : ℕ) (_ : i < Nat.log 2 (cutoffL n)+1) (y : UnitAddCircle) :
      (∑ a∈firstBandStripe n i, (wrappedImage a E).indicator (fun _ : UnitAddCircle => (1:ℝ)) y) ≤
        26*((2^i:ℕ):ℝ)/S := by
    let s := firstBandStripe n i
    let D : ℝ := (2^i:ℕ)
    by_cases hempty : s=∅
    · change (∑ a∈s, (wrappedImage a E).indicator (fun _ : UnitAddCircle => (1:ℝ)) y) ≤ _
      simpa [hempty,D] using (by positivity : 0≤26*D/S)
    obtain ⟨a,hai⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨hDlo,hDsq,hDlt⟩ := hstripe i a hai
    apply wrapped_overlap_from_witness_bound s hM
      (fun b hb => ⟨(firstBandStripe_geometry hb).1,(firstBandStripe_geometry hb).2.1⟩) hclose
    intro rows v hrows
    obtain ⟨hEq,hlo,hhi,hap⟩ | ⟨hUpper,hqUp,hap,hlo⟩ := hcase
    · have hRD : S≤D := by rwa [hEq]
      have hDM : D*S≤(M:ℝ) := by
        have h := mul_le_mul_of_nonneg_left hRD (show 0≤D by positivity)
        nlinarith only [h,hDsq]
      have cnt := high_rational_overlap hM hS hq hcop hDsq hDM hlo hhi hap hrows
      apply cnt.trans
      have hd : 1≤D/S := (le_div_iff₀ hS).2 (by simpa using hRD)
      change 13*(1+D/S)≤26*D/S
      calc
        _ ≤ 26*(D/S) := by linarith only [hd]
        _ = _ := by ring
    · have hrad : (q:ℝ)*max 1 ((M:ℝ)*|β|)≤S := by
        rw [mul_max_of_nonneg _ _ hqr.le]
        exact max_le (by simpa using hqUp) (by simpa only [←mul_assoc] using hap)
      have hSep : (q:ℝ)*(4*D/(M:ℝ)+D*|β|)<1 := by
        apply lt_of_mul_lt_mul_right _ hM.le
        calc
          _ = 4*D*(q:ℝ)+D*((q:ℝ)*(M:ℝ)*|β|) := by
            field_simp [hM.ne']
          _ ≤ 4*D*S+D*S := by gcongr
          _ ≤ 5*D*(localOverlapRadius N:ℝ) := by
            have h := mul_le_mul_of_nonneg_left hUpper (show 0≤D by positivity)
            nlinarith only [h]
          _ < 1*(M:ℝ) := by simpa only [one_mul] using hDlt
      have hRadD := hrad.trans (hUpper.trans hDlo)
      have cnt := low_rational_overlap_bound hM hq hcop hSep hRadD hrows
      apply cnt.trans
      have hSD : 0<S/2 := by positivity
      calc
        _ ≤ 5*D/(S/2) := div_le_div_of_nonneg_left (by positivity) hSD hlo
        _ = 10*D/S := by ring
        _ ≤ _ := by
          gcongr
          norm_num
  have hest := hmass n hn2 E hE l u hsub (ha.1.trans ha.2) hlen 26 S (by norm_num) hS hcnt
  apply hest.trans
  have bound : (n:ℝ)^(1+1/10000:ℝ)≤9*(N:ℝ)^(1+1/10000:ℝ) := by
    calc
      _ ≤ (3*(N:ℝ))^(1+1/10000:ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmax) (by norm_num)
      _ = (3:ℝ)^(1+1/10000:ℝ)*(N:ℝ)^(1+1/10000:ℝ) :=
        Real.mul_rpow (by norm_num : (0:ℝ)≤3) (Nat.cast_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3)
          (by norm_num : (1+1/10000:ℝ)≤2)).trans_eq ((Real.rpow_natCast (3:ℝ) 2).trans (by norm_num))
  calc
    _ ≤ A*26*(9*(N:ℝ)^(1+1/10000:ℝ))/S := by gcongr
    _ = _ := by ring

end B13LeftOverlap

end

section

open Finset MeasureTheory TypeTwoDiagonal DyadicMixedB4Fourier

namespace B13LocalProjection

noncomputable section

def grid (M i : ℕ) : Set ℝ := Set.Icc ((i : ℝ) / M) (((i : ℝ) + 1) / M)

def poly (L : ℕ) (v : ℕ → ℂ) (t : ℝ) :=
  ∑ j ∈ range L, v j * mode (j : ℤ) t

private theorem one_parity_separation {M : ℕ} (hM : 0 < M) {p : ℕ → ℝ} {i j : ℕ}
    (hi : p i ∈ grid M i) (hj : p j ∈ grid M j)
    (hp : Nat.mod i 2 = Nat.mod j 2) (hne : i ≠ j) :
    1 / (M : ℝ) ≤ |p i - p j| := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have forward {a b : ℕ} (h : a + 2 ≤ b) (ha : p a ∈ grid M a) (hb : p b ∈ grid M b) :
      1 / (M : ℝ) ≤ p b - p a := by
    have hr : (a : ℝ) + 2 ≤ b := by exact_mod_cast h
    have hd := div_le_div_of_nonneg_right hr hMr.le
    have hale : p a ≤ ((a : ℝ) + 1) / M := ha.2
    have hble : (b : ℝ) / M ≤ p b := hb.1
    rw [add_div] at hd hale
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div] at hd
    linarith
  have hi' : Nat.mod i 2 + 2 * (i / 2) = i := Nat.mod_add_div i 2
  have hj' : Nat.mod j 2 + 2 * (j / 2) = j := Nat.mod_add_div j 2
  have hgap : i + 2 ≤ j ∨ j + 2 ≤ i := by omega
  rcases hgap with h | h
  · rw [abs_sub_comm]
    exact (forward h hi hj).trans (le_abs_self _)
  · exact (forward h hj hi).trans (le_abs_self _)

theorem grid_sample_bound {M L : ℕ} (hM : 0 < M) (v : ℕ → ℂ)
    (S : Finset ℕ) (hS : S ⊆ range M) (p : ℕ → ℝ)
    (hp : ∀ i ∈ S, p i ∈ grid M i) :
    (∑ i ∈ S, ‖poly L v (p i)‖^2) ≤
      (6 * M + 12 * (1 + 2 * Real.pi * L)) * ∑ j ∈ range L, ‖v j‖^2 := by
  classical
  let d : ℝ := 1 / (2 * (M : ℝ))
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * (M : ℝ))).mpr (by linarith)
  have d2 : 2 * d = 1 / (M : ℝ) := by dsimp [d]; field_simp
  have half (T : Finset ℕ) (hT : T ⊆ S)
      (same : ∀ i ∈ T, ∀ j ∈ T, Nat.mod i 2 = Nat.mod j 2) :
      (∑ i ∈ T, ‖poly L v (p i)‖^2) ≤
        (3 * M + 6 * (1 + 2 * Real.pi * L)) * ∑ j ∈ range L, ‖v j‖^2 := by
    have sep {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
        2 * d ≤ |p i - p j| := by
      rw [d2]
      exact one_parity_separation hM (hp _ (hT hi)) (hp _ (hT hj)) (same _ hi _ hj) hne
    have injective : Set.InjOn p (T : Set ℕ) := by
      intro i hi j hj heq
      by_contra! hne
      have h := sep hi hj hne
      rw [heq, sub_self, abs_zero] at h
      linarith
    have unit : (T.image p : Set ℝ) ⊆ Set.Icc 0 1 := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show t ∈ T.image p from ht)
      obtain ⟨lo,up⟩ := hp i (hT hi)
      have him : (i : ℝ) + 1 ≤ M := by exact_mod_cast (mem_range.mp (hS (hT hi)))
      refine ⟨(by positivity : 0 ≤ (i : ℝ) / M).trans lo, up.trans ?_⟩
      exact (div_le_one hMr).mpr him
    have pairwise : (T.image p : Set ℝ).Pairwise (fun x y => 2 * d ≤ |x - y|) := by
      intro x hx y hy hxy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show x ∈ T.image p from hx)
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (show y ∈ T.image p from hy)
      exact sep hi hj (fun h => hxy (congrArg p h))
    have h := additive_large_sieve L v (T.image p) hd hd1 unit pairwise
    change (∑ t ∈ T.image p, ‖poly L v t‖^2) ≤ _ at h
    rw [sum_image injective, d2] at h
    convert h using 2
    field_simp
  let P : ℕ → Prop := fun i => Nat.mod i 2 = 0
  have a := half (S.filter P) (filter_subset _ _) (by
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have b := half (S.filter fun i => ¬P i) (filter_subset _ _) (by
    intro i hi j hj
    have hi' : Nat.mod i 2 ≠ 0 := (mem_filter.mp hi).2
    have hj' : Nat.mod j 2 ≠ 0 := (mem_filter.mp hj).2
    have hi2 : Nat.mod i 2 < 2 := Nat.mod_lt i (by decide)
    have hj2 : Nat.mod j 2 < 2 := Nat.mod_lt j (by decide)
    omega)
  rw [← sum_filter_add_sum_filter_not S P]
  exact (add_le_add a b).trans_eq (by ring)

theorem grid_prefix_bound {M : ℕ} (hM : 0 < M) (k : ℕ) (v : ℕ → ℂ)
    (p : ℕ → ℝ) (hp : ∀ i ∈ range M, p i ∈ grid M i) (r : ℕ → ℕ) :
    (∑ i ∈ range M, ‖poly (min (2^k) (r i)) v (p i)‖^2) ≤
      ((k : ℝ) + 1)^2 * (6 * M + 12 * (1 + 2 * Real.pi * (2^k : ℕ))) *
        ∑ j ∈ range (2^k), ‖v j‖^2 := by
  classical
  let L : ℕ := 2^k
  let D : ℝ := 6 * M + 12 * (1 + 2 * Real.pi * L)
  let F i j := v j * mode (j : ℤ) (p i)
  let energy j := ‖v j‖^2
  have common : ∀ S ⊆ range M, ∀ l u, u ≤ L →
      (∑ i ∈ S, ‖blockSum (F i) l u‖^2) ≤ D * blockSum energy l u := by
    intro S hS l u hu
    let w j := if j ∈ Ico l u then v j else 0
    have hfilter : (range L).filter (fun x => x ∈ Ico l u) = Ico l u := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    have hpoly i : poly L w (p i) = blockSum (F i) l u := by
      unfold poly blockSum
      simp_rw [w, ite_mul, zero_mul]
      rw [← sum_filter, hfilter]
    have henergy : (∑ j ∈ range L, ‖w j‖^2) = blockSum energy l u := by
      unfold blockSum
      simp_rw [w, apply_ite (fun z : ℂ => ‖z‖^2), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      rw [← sum_filter, hfilter]
    have raw := grid_sample_bound hM w S hS p (fun i hi => hp i (hS hi)) (L := L)
    simpa only [hpoly, henergy] using raw
  have b := dyadic_prefix_bound (range M) F energy (fun _ => sq_nonneg _) L D
    (by dsimp [D]; positivity) common r k 0 (range M) (Subset.rfl) (by simp [L])
  simpa only [blockSum, poly, F, energy, D, L, Nat.zero_add, Nat.Ico_zero_eq_range] using b

theorem grid_prefix_envelope {M : ℕ} (hM : 0 < M) (k : ℕ) (v : ℕ → ℂ) :
    ∃ W : ℕ → ℝ, (∀ i, 0 ≤ W i) ∧
      (∀ i ∈ range M, ∀ t ∈ grid M i, ∀ r ≤ 2^k, ‖poly r v t‖^2 ≤ W i) ∧
      (∑ i ∈ range M, W i) ≤ ((k : ℝ) + 1)^2 *
        (6 * M + 12 * (1 + 2 * Real.pi * (2^k : ℕ))) * ∑ j ∈ range (2^k), ‖v j‖^2 := by
  classical
  have cont r : Continuous (fun t => ‖poly r v t‖^2) := by
    have hp : Continuous (poly r v) :=
      continuous_finsetSum (range r) (fun (j : ℕ) _ =>
        (continuous_const : Continuous fun _ : ℝ => v j).mul (continuous_mode (j : ℤ)))
    exact hp.norm.pow 2
  have opt (i r : ℕ) : ∃ t ∈ grid M i, ∀ s ∈ grid M i, ‖poly r v s‖^2 ≤ ‖poly r v t‖^2 := by
    have nonempty : (grid M i).Nonempty := by
      refine ⟨(i : ℝ) / M, le_rfl, ?_⟩
      gcongr
      exact le_add_of_nonneg_right (by norm_num)
    obtain ⟨t, ht, htmax⟩ := isCompact_Icc.exists_isMaxOn nonempty (cont r).continuousOn
    exact ⟨t, ht, fun _ h => htmax h⟩
  choose p hp top using opt
  have maxcut (i : ℕ) :
      ∃ r ∈ range (2^k + 1), ∀ s ∈ range (2^k + 1), ‖poly s v (p i s)‖^2 ≤ ‖poly r v (p i r)‖^2 :=
    exists_max_image (range (2^k + 1)) _ (by simp)
  choose r hr hrmax using maxcut
  let W i := ‖poly (r i) v (p i (r i))‖^2
  refine ⟨W, fun _ => sq_nonneg _, ?_, ?_⟩
  · intro i _hi t ht s hs
    exact (top i s t ht).trans (hrmax i s (by simpa using hs))
  · apply (le_of_eq (sum_congr rfl (fun i _ => ?_))).trans
      (grid_prefix_bound hM k v _ (fun i _ => hp i (r i)) r)
    rw [min_eq_right (by simpa using hr i)]

def cell (M i : ℕ) : Set ℝ := Set.Ioc ((i : ℝ) / M) (((i : ℝ) + 1) / M)

theorem cell_subset_unit {M i : ℕ} (hM : 0 < M) (hi : i < M) :
    cell M i ⊆ Set.Ioc 0 1 := by
  intro t ht
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hcast : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
  exact ⟨(by positivity : 0 ≤ (i : ℝ) / M).trans_lt ht.1, ht.2.trans ((div_le_one hMr).mpr hcast)⟩

theorem cells_integral {M : ℕ} (hM : 0 < M) {g : ℝ → ℝ}
    (hg : Integrable g unitMeasure) :
    (∫ t, g t ∂unitMeasure) = ∑ i ∈ range M, ∫ t in cell M i, g t := by
  let edge (i : ℕ) : ℝ := (i : ℝ) / M
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hedge0 : edge 0 = 0 := by simp [edge]
  have hedgeM : edge M = 1 := div_self hMr.ne'
  have emono i : edge i ≤ edge (i + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) hMr.le
  have subset i (hi : i < M) : cell M i ⊆ Set.Ioc 0 1 := by
    intro t ht
    have hcast : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
    have hlow : 0 ≤ (i : ℝ) / M := by positivity
    exact ⟨hlow.trans_lt ht.1, ht.2.trans ((div_le_one hMr).mpr hcast)⟩
  have h_int i (hi : i < M) : IntervalIntegrable g volume (edge i) (edge (i + 1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (emono i)).mpr
    have h : IntegrableOn g (Set.Ioc 0 1) volume := hg
    simpa only [edge, Nat.cast_add, Nat.cast_one, cell] using h.mono_set (subset i hi)
  calc
    _ = ∫ t in (0 : ℝ)..1, g t := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      rfl
    _ = ∑ i ∈ range M, ∫ t in edge i..edge (i + 1), g t := by
      rw [intervalIntegral.sum_integral_adjacent_intervals h_int, hedge0, hedgeM]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_of_le (emono i)]
      simp only [cell, edge, Nat.cast_add, Nat.cast_one]

private theorem l2_cauchy {μ : Measure ℝ} {f g : ℝ → ℝ} (hf0 : 0 ≤ᵐ[μ] f)
    (hg0 : 0 ≤ᵐ[μ] g) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ t, f t * g t ∂μ)^2 ≤ (∫ t, f t ^ 2 ∂μ) * (∫ t, g t ^ 2 ∂μ) := by
  have conj : Real.HolderConjugate 2 2 := by
    norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg conj hf0 hg0
    (by simpa using hf) (by simpa using hg)
  have hp : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x => Real.rpow_natCast x 2
  simp only [hp, ← Real.sqrt_eq_rpow] at h
  have nonneg : 0 ≤ ∫ t, f t * g t ∂μ :=
    integral_nonneg_of_ae (by filter_upwards [hf0, hg0] with t a b using mul_nonneg a b)
  refine (pow_le_pow_left₀ nonneg h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem restricted_cauchy {A B : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ioc 0 1) (hA : Continuous A) (hB : Continuous B)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ t ∈ s, ‖B t‖ ≤ K) :
    (∫ t in s, ‖A t * B t‖)^2 ≤ K^2 * (volume s).toReal * ∫ t in s, ‖A t‖^2 := by
  let μ := volume.restrict s
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsub).trans_lt (by rw [Real.volume_Ioc]; simp)⟩
  have hAA : Integrable (fun t => ‖A t‖^2) μ :=
    ((hA.norm.pow 2).intervalIntegrable (μ := volume) 0 1).1.mono_set hsub
  have hLp : MemLp (fun t => ‖A t‖) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hA.norm.aestronglyMeasurable).mpr
    simpa only [norm_norm] using hAA
  have oneLp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const _
  have hCS := l2_cauchy (Filter.Eventually.of_forall fun t => norm_nonneg (A t))
    (Filter.Eventually.of_forall fun _ => (zero_le_one : (0 : ℝ) ≤ 1)) hLp oneLp
  simp only [mul_one, one_pow, integral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply_univ, μ] at hCS
  have hmulInt : IntegrableOn (fun t => ‖A t * B t‖) s volume :=
    (((hA.mul hB).norm).intervalIntegrable (μ := volume) 0 1).1.mono_set hsub
  have hscaleInt : IntegrableOn (fun t => K * ‖A t‖) s volume :=
    ((continuous_const.mul hA.norm).intervalIntegrable (μ := volume) 0 1).1.mono_set hsub
  have hm : (∫ t in s, ‖A t * B t‖) ≤ K * ∫ t in s, ‖A t‖ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hmulInt hscaleInt hs
    intro t ht
    rw [norm_mul, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hbound t ht) (norm_nonneg _)
  calc
    _ ≤ (K * ∫ t in s, ‖A t‖)^2 :=
      pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hm 2
    _ = K^2 * (∫ t in s, ‖A t‖)^2 := mul_pow _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hCS (sq_nonneg K)).trans_eq (by ring)

theorem weighted_grid_norm_bound {M : ℕ} (hM : 0 < M) (f test : ℝ → ℂ) (a b : ℝ → ℝ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (haLp : MemLp a 2 unitMeasure) (hbLp : MemLp b 2 unitMeasure)
    (hf : ∀ t, ‖f t‖ ≤ a t * b t) (ht : AEStronglyMeasurable test unitMeasure)
    (cap : ℝ) (hcap : ∀ t, ‖test t‖ ≤ cap) (hcap0 : 0 ≤ cap)
    (U : ℕ → ℝ) (hU : ∀ i, 0 ≤ U i)
    (testCells : ∀ i ∈ range M, ∀ t ∈ cell M i, ‖test t‖^2 ≤ U i)
    (E : ℝ) (cellsBound : ∀ i ∈ range M, (∫ t in cell M i, a t ^ 2) ≤ E) :
    ‖∫ t, f t * test t ∂unitMeasure‖^2 ≤
      (∫ t, b t ^ 2 ∂unitMeasure) * E * ∑ i ∈ range M, U i := by
  let v t := a t * ‖test t‖
  have hv0 t : 0 ≤ v t := mul_nonneg (ha t) (norm_nonneg _)
  have hvLp : MemLp v 2 unitMeasure := by
    apply (haLp.mul_const cap).mono' (haLp.aestronglyMeasurable.mul ht.norm)
    apply Filter.Eventually.of_forall
    intro t
    change ‖v t‖ ≤ a t * cap
    rw [Real.norm_of_nonneg (hv0 t)]
    exact mul_le_mul_of_nonneg_left (hcap t) (ha t)
  have vb : Integrable (fun t => v t * b t) unitMeasure := hvLp.integrable_mul hbLp
  have normBound : ‖∫ t, f t * test t ∂unitMeasure‖ ≤ ∫ t, v t * b t ∂unitMeasure := by
    apply norm_integral_le_of_norm_le vb
    apply Filter.Eventually.of_forall
    intro t
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (hf t) (norm_nonneg _)).trans_eq
    unfold v
    ring
  have hCS := l2_cauchy (Filter.Eventually.of_forall hv0) (Filter.Eventually.of_forall hb) hvLp hbLp
  have intSquare {g : ℝ → ℝ} (hLp : MemLp g 2 unitMeasure) (h0 : ∀ t, 0 ≤ g t) :
      Integrable (fun t => g t ^ 2) unitMeasure := by
    convert (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp using 1
    funext t
    rw [Real.norm_of_nonneg (h0 t)]
  have hvInt := intSquare hvLp hv0
  have haInt := intSquare haLp ha
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have subset i (hi : i ∈ range M) : cell M i ⊆ Set.Ioc 0 1 := by
    intro t ht
    have hcast : (i : ℝ) + 1 ≤ M := by exact_mod_cast (mem_range.mp hi)
    exact ⟨(by positivity : 0 ≤ (i : ℝ) / M).trans_lt ht.1, ht.2.trans ((div_le_one hMr).mpr hcast)⟩
  have cellInt {g : ℝ → ℝ} (hg : Integrable g unitMeasure) (i : ℕ) (hi : i ∈ range M) :
      IntegrableOn g (cell M i) volume :=
    (show IntegrableOn g (Set.Ioc 0 1) volume from hg).mono_set (subset i hi)
  have boundCell (i : ℕ) (hi : i ∈ range M) :
      (∫ t in cell M i, v t ^ 2) ≤ U i * E := by
    calc
      _ ≤ ∫ t in cell M i, U i * a t ^ 2 := by
        apply setIntegral_mono_on (cellInt hvInt i hi) ((cellInt haInt i hi).const_mul (U i)) measurableSet_Ioc
        intro t ht
        unfold v
        rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (testCells i hi t ht) (sq_nonneg _)
      _ = U i * ∫ t in cell M i, a t ^ 2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (cellsBound i hi) (hU i)
  have sumBound : (∫ t, v t^2 ∂unitMeasure) ≤ E * ∑ i ∈ range M, U i := by
    rw [cells_integral hM hvInt, mul_sum]
    refine sum_le_sum fun i hi => (boundCell i hi).trans_eq (mul_comm _ _)
  have hbint : 0 ≤ ∫ t, b t ^ 2 ∂unitMeasure := integral_nonneg fun t => sq_nonneg (b t)
  have order := mul_le_mul_of_nonneg_right sumBound hbint
  calc
    _ ≤ (∫ t, v t * b t ∂unitMeasure)^2 := pow_le_pow_left₀ (norm_nonneg _) normBound 2
    _ ≤ (∫ t, v t^2 ∂unitMeasure) * (∫ t, b t^2 ∂unitMeasure) := hCS
    _ ≤ _ := order.trans_eq (by ring)

private theorem phase_shift (N j : ℕ) (t : ℝ) :
    TypeTwoDiagonal.phase (N + j) t =
      TypeTwoDiagonal.phase N t * star (mode (j : ℤ) t) := by
  have ht : star (mode (j : ℤ) t) = mode (- (j : ℤ)) t := by
    simpa [mode, frequency] using mode_mul_conj (0 : ℤ) (j : ℤ) t
  rw [ht]
  unfold TypeTwoDiagonal.phase mode frequency
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_norm (N : ℕ) (t : ℝ) : ‖TypeTwoDiagonal.phase N t‖ = 1 := by
  unfold TypeTwoDiagonal.phase
  rw [Complex.norm_exp]
  simp

def testPoly (N L : ℕ) (v : ℕ → ℂ) (threshold : ℝ → ℕ) (t : ℝ) :=
  ∑ j ∈ range L, if threshold t ≤ j then star (v j) * TypeTwoDiagonal.phase (N + j) t else 0

theorem testPoly_eq (N L : ℕ) (v : ℕ → ℂ) (threshold : ℝ → ℕ) (t : ℝ) :
    testPoly N L v threshold t =
      TypeTwoDiagonal.phase N t * star (poly L v t - poly (min L (threshold t)) v t) := by
  let r := min L (threshold t)
  let z j := v j * mode (j : ℤ) t
  have early : (range L).filter (fun j => j < threshold t) = range r := by
    ext j
    simp [r, lt_min_iff, and_comm]
  have split : poly r v t +
      (∑ j ∈ (range L).filter (fun j => ¬ j < threshold t), z j) = poly L v t := by
    unfold poly
    rw [← early]
    exact sum_filter_add_sum_filter_not (range L) (fun j => j < threshold t) z
  have tail : (∑ j ∈ (range L).filter (fun j => ¬ j < threshold t), z j) =
      poly L v t - poly r v t := eq_sub_of_add_eq' split
  unfold testPoly
  simp_rw [phase_shift, show ∀ j : ℕ, star (v j) *
    (TypeTwoDiagonal.phase N t * star (mode (j : ℤ) t)) =
      TypeTwoDiagonal.phase N t * star (z j) by intro j; unfold z; rw [star_mul]; ring]
  simp_rw [show ∀ j : ℕ, (if threshold t ≤ j then
      TypeTwoDiagonal.phase N t * star (z j) else 0) =
      TypeTwoDiagonal.phase N t * (if threshold t ≤ j then star (z j) else 0) by
        intro j
        split_ifs <;> simp]
  rw [← mul_sum]
  congr 1
  simp only [← not_lt, ← sum_filter, ← star_sum, tail, r]

theorem testPoly_cell_envelope {M : ℕ} (hM : 0 < M) (N k : ℕ) (v : ℕ → ℂ)
    (threshold : ℝ → ℕ) :
    ∃ W : ℕ → ℝ, (∀ i, 0 ≤ W i) ∧
      (∀ i ∈ range M, ∀ t ∈ cell M i, ‖testPoly N (2^k) v threshold t‖^2 ≤ W i) ∧
      (∑ i ∈ range M, W i) ≤
        4 * ((k : ℝ) + 1)^2 * (6 * M + 12 * (1 + 2 * Real.pi * (2^k : ℕ))) *
          ∑ j ∈ range (2^k), ‖v j‖^2 := by
  obtain ⟨U, hU, hCell, hSum⟩ := grid_prefix_envelope hM k v
  refine ⟨fun i => 4 * U i, fun i => mul_nonneg (by norm_num) (hU i), ?_, ?_⟩
  · intro i hi t ht
    have hg : t ∈ grid M i := ⟨ht.1.le, ht.2⟩
    have a := hCell i hi t hg (2^k) le_rfl
    have b := hCell i hi t hg (min (2^k) (threshold t)) (min_le_left _ _)
    rw [testPoly_eq, norm_mul, phase_norm, one_mul, norm_star]
    have ht' := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (poly (2^k) v t) (poly (min (2^k) (threshold t)) v t)) 2
    have sq := sq_nonneg (‖poly (2^k) v t‖ - ‖poly (min (2^k) (threshold t)) v t‖)
    nlinarith only [a, b, ht', sq]
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hSum (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

def movingCoefficient (f : ℝ → ℂ) (threshold : ℝ → ℕ) (N j : ℕ) : ℂ :=
  ∫ t, if threshold t ≤ j then f t * TypeTwoDiagonal.phase (N + j) t else 0 ∂unitMeasure

private theorem moving_integrand_integrable {f : ℝ → ℂ} (hf : Integrable f unitMeasure)
    {threshold : ℝ → ℕ} (hthreshold : Measurable threshold) (N j : ℕ) :
    Integrable (fun t => if threshold t ≤ j then f t * TypeTwoDiagonal.phase (N + j) t else 0)
      unitMeasure := by
  have cont : Continuous (TypeTwoDiagonal.phase (N+j)) := by
    unfold TypeTwoDiagonal.phase
    fun_prop
  have hfull : Integrable (fun t => f t * TypeTwoDiagonal.phase (N+j) t) unitMeasure := by
    apply hf.norm.mono (hf.aestronglyMeasurable.mul cont.aestronglyMeasurable)
    refine Filter.Eventually.of_forall fun t => ?_
    change ‖f t * TypeTwoDiagonal.phase (N+j) t‖ ≤ ‖‖f t‖‖
    rw [norm_mul, phase_norm, mul_one, norm_norm]
  have hset : MeasurableSet {t | threshold t ≤ j} := measurableSet_le hthreshold measurable_const
  convert hfull.indicator hset using 1
  funext t
  simp only [Set.indicator, Set.mem_setOf_eq]

theorem movingCoefficient_add {f g : ℝ → ℂ} (hf : Integrable f unitMeasure)
    (hg : Integrable g unitMeasure) {threshold : ℝ → ℕ} (hthreshold : Measurable threshold)
    (N j : ℕ) :
    movingCoefficient (fun t => f t + g t) threshold N j =
      movingCoefficient f threshold N j + movingCoefficient g threshold N j := by
  unfold movingCoefficient
  rw [← integral_add (moving_integrand_integrable hf hthreshold N j)
    (moving_integrand_integrable hg hthreshold N j)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  by_cases h : threshold t ≤ j <;> simp [h, add_mul]

theorem movingCoefficient_sum {I : Type*} (S : Finset I) (f : I → ℝ → ℂ)
    (hf : ∀ i ∈ S, Integrable (f i) unitMeasure) {threshold : ℝ → ℕ}
    (hthreshold : Measurable threshold) (N j : ℕ) :
    movingCoefficient (fun t => ∑ i ∈ S, f i t) threshold N j =
      ∑ i ∈ S, movingCoefficient (f i) threshold N j := by
  unfold movingCoefficient
  rw [← integral_finsetSum _ (fun i hi => moving_integrand_integrable (hf i hi) hthreshold N j)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  by_cases h : threshold t ≤ j <;> simp [h, sum_mul]

theorem moving_projection_bound {M : ℕ} (hM : 0 < M) (N k : ℕ)
    (f : ℝ → ℂ) (hfInt : Integrable f unitMeasure)
    (threshold : ℝ → ℕ) (hthreshold : Measurable threshold)
    (S : Finset ℕ) (hS : S ⊆ range (2^k)) (a b : ℝ → ℝ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (haLp : MemLp a 2 unitMeasure) (hbLp : MemLp b 2 unitMeasure)
    (hdom : ∀ t, ‖f t‖ ≤ a t * b t) (E : ℝ)
    (cellsBound : ∀ i ∈ range M, (∫ t in cell M i, a t^2) ≤ E) :
    (∑ j ∈ S, ‖movingCoefficient f threshold N j‖^2) ≤
      (∫ t, b t ^ 2 ∂unitMeasure) * E *
        (4 * ((k : ℝ) + 1)^2 * (6 * M + 12 * (1 + 2 * Real.pi * (2^k : ℕ)))) := by
  classical
  let L : ℕ := 2^k
  let c := movingCoefficient f threshold N
  let v j := if j ∈ S then c j else 0
  let energy := ∑ j ∈ S, ‖c j‖^2
  let test := testPoly N L v threshold
  let cap := ∑ j ∈ range L, ‖v j‖
  have hrange : (∑ j ∈ range L, ‖v j‖^2) = energy := by
    symm
    unfold v energy
    have e : (range L).filter (fun j => j ∈ S) = S := by
      ext j
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hS h,h⟩⟩
    simp_rw [apply_ite (fun z : ℂ => ‖z‖^2), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [← sum_filter, e]
  have hphase r : Continuous (TypeTwoDiagonal.phase r) := by
    unfold TypeTwoDiagonal.phase
    fun_prop
  have hset (j : ℕ) : MeasurableSet {t | threshold t ≤ j} :=
    measurableSet_le hthreshold measurable_const
  have testMeas : Measurable test := by
    unfold test testPoly
    exact Finset.measurable_sum _ (fun j _ =>
      ((continuous_const : Continuous fun _ : ℝ => star (v j)).mul (hphase (N + j))).measurable.ite
        (hset j) measurable_const)
  have hcap t : ‖test t‖ ≤ cap := by
    unfold test testPoly cap
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    split_ifs <;> simp [norm_mul, phase_norm]
  have hcap0 : 0 ≤ cap := sum_nonneg fun _ _ => norm_nonneg _
  let g j t := if threshold t ≤ j then f t * TypeTwoDiagonal.phase (N + j) t else 0
  have gInt j : Integrable (g j) unitMeasure := moving_integrand_integrable hfInt hthreshold N j
  have pairing : (∫ t, f t * test t ∂unitMeasure) = (energy : ℂ) := by
    calc
      _ = ∫ t, ∑ j ∈ range L, star (v j) * g j t ∂unitMeasure := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        change f t * (∑ j ∈ range L,
          if threshold t ≤ j then star (v j) * TypeTwoDiagonal.phase (N + j) t else 0) =
          ∑ j ∈ range L, star (v j) * g j t
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        unfold g
        split_ifs <;> ring
      _ = ∑ j ∈ range L, star (v j) * c j := by
        rw [integral_finsetSum _ (fun j _ => (gInt j).const_mul (star (v j)))]
        apply sum_congr rfl
        intro j _
        exact integral_const_mul _ _
      _ = ∑ j ∈ range L, ((‖v j‖^2 : ℝ) : ℂ) := by
        apply sum_congr rfl
        intro j _
        by_cases h : j ∈ S
        · rw [show v j = c j by simp [v, h], mul_comm]
          change c j * (starRingEnd ℂ) (c j) = ((‖c j‖^2 : ℝ) : ℂ)
          rw [Complex.ofReal_pow]
          exact Complex.mul_conj' (c j)
        · simp [v, h]
      _ = _ := by rw [← Complex.ofReal_sum, hrange]
  have en0 : 0 ≤ energy := sum_nonneg fun _ _ => sq_nonneg _
  let P := 4 * ((k : ℝ) + 1)^2 * (6 * M + 12 * (1 + 2 * Real.pi * (2^k : ℕ)))
  have E0 : 0 ≤ E := (integral_nonneg fun _ => sq_nonneg _).trans
    (cellsBound 0 (mem_range.mpr hM))
  have rhs0 : 0 ≤ (∫ t, b t ^ 2 ∂unitMeasure) * E :=
    mul_nonneg (integral_nonneg fun _ => sq_nonneg _) E0
  obtain ⟨W, hW, wCells, wSum⟩ := testPoly_cell_envelope hM N k v threshold
  have wEnergy : (∑ j ∈ range M, W j) ≤ P * energy := by simpa only [P, L, hrange] using wSum
  have square : energy^2 ≤ (∫ t, b t ^ 2 ∂unitMeasure) * E * (P * energy) := by
    have h := weighted_grid_norm_bound hM f test a b ha hb haLp hbLp hdom
      testMeas.aestronglyMeasurable cap hcap hcap0 W hW wCells E cellsBound
    rw [pairing, Complex.norm_real, Real.norm_of_nonneg en0] at h
    exact h.trans (mul_le_mul_of_nonneg_left wEnergy rhs0)
  change energy ≤ (∫ t, b t ^ 2 ∂unitMeasure) * E * P
  by_cases he : energy = 0
  · rw [he]
    exact mul_nonneg rhs0 (by unfold P; positivity)
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne en0 (Ne.symm he))
    convert square using 1 <;> ring

end

end B13LocalProjection

end

section

open Finset MeasureTheory

namespace B13LowSectors

noncomputable section

def radius (M R q : ℕ) : ℝ := (R : ℝ) / ((q : ℝ) * M)

def rationalCell (M R q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - radius M R q) ((a : ℝ) / q + radius M R q)

def low (M R : ℕ) : Set ℝ :=
  ⋃ q ∈ Icc 1 R, ⋃ a ∈ range (q + 1),
    if Nat.Coprime a q then rationalCell M R q a else ∅

theorem low_measurable (M R : ℕ) : MeasurableSet (low M R) := by
  unfold low
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq =>
    MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun ha => ?_
  split_ifs
  · exact measurableSet_Icc
  · exact MeasurableSet.empty

theorem mem_low {M R : ℕ} {t : ℝ} :
    t ∈ low M R ↔ ∃ q a : ℕ, 0 < q ∧ q ≤ R ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / q| ≤ radius M R q := by
  simp only [low, Set.mem_iUnion, mem_Icc, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨q, ⟨hq,hr⟩, a, ha, ht⟩
    change t ∈ (if Nat.Coprime a q then rationalCell M R q a else ∅) at ht
    by_cases hc : Nat.Coprime a q
    · rw [if_pos hc] at ht
      change (a : ℝ) / q - radius M R q ≤ t ∧ t ≤ (a : ℝ) / q + radius M R q at ht
      refine ⟨q,a,hq,hr,ha,hc,abs_le.mpr ?_⟩
      constructor <;> linarith [ht.1, ht.2]
    · simp [hc] at ht
  · rintro ⟨q,a,hq,hr,ha,hc,ht⟩
    refine ⟨q,⟨hq,hr⟩,a,ha,?_⟩
    change t ∈ (if Nat.Coprime a q then rationalCell M R q a else ∅)
    rw [if_pos hc]
    obtain ⟨l,r⟩ := abs_le.mp ht
    constructor <;> linarith

theorem low_mono {M R R' : ℕ} (h : R ≤ R') : low M R ⊆ low M R' := by
  intro t ht
  obtain ⟨q,a,hq,hR,ha,hc,he⟩ := mem_low.mp ht
  refine mem_low.mpr ⟨q,a,hq,hR.trans h,ha,hc,he.trans ?_⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem low_volume {M R : ℕ} (hM : 0 < M) :
    volume (low M R) ≤ ENNReal.ofReal (4 * (R : ℝ)^2 / M) := by
  classical
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have width q a : volume (rationalCell M R q a) = ENNReal.ofReal (2 * radius M R q) := by
    rw [rationalCell, Real.volume_Icc]
    congr 1
    ring
  have per q (hq : q ∈ Icc 1 R) :
      volume (⋃ a ∈ range (q + 1), if Nat.Coprime a q then rationalCell M R q a else ∅) ≤
        ENNReal.ofReal (4 * (R : ℝ) / M) := by
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
    apply (measure_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ _a ∈ range (q + 1), ENNReal.ofReal (2 * radius M R q) := by
        apply sum_le_sum
        intro a _
        by_cases hc : Nat.Coprime a q
        · rw [if_pos hc, width]
        · rw [if_neg hc, measure_empty]
          positivity
      _ = ENNReal.ofReal (((q + 1 : ℕ) : ℝ) * (2 * radius M R q)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have e : (↑(q + 1) : ENNReal) = ENNReal.ofReal (((q + 1 : ℕ) : ℝ)) :=
          (ENNReal.ofReal_natCast _).symm
        rw [e, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (((q + 1 : ℕ) : ℝ)))]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        push_cast
        unfold radius
        have hbase : (q : ℝ) + 1 ≤ 2 * q := by linarith
        calc
          _ ≤ (2 * (q : ℝ)) * (2 * ((R : ℝ) / ((q : ℝ) * M))) :=
            mul_le_mul_of_nonneg_right hbase (by positivity)
          _ = _ := by field_simp; ring
  unfold low
  refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum per).trans_eq ?_)
  calc
    _ = ENNReal.ofReal ((R : ℝ) * (4 * (R : ℝ) / M)) := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ = _ := by congr 1; ring

theorem high_approximation {M R : ℕ} (hR : 0 < R) (hRM : R ≤ M) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (high : t ∉ low M R) :
    ∃ q a : ℕ, R < q ∧ q * R ≤ M ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / q| ≤ radius M R q := by
  let Q := M / R
  have hQ : 0 < Q := Nat.div_pos hRM hR
  obtain ⟨r, ha, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hQ
  let q := r.den
  have hq : 0 < q := r.pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) < (Q : ℝ) + 1 := by
    have h : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  have hM : (0 : ℝ) < M := by exact_mod_cast hR.trans_le hRM
  have hsmall : |t - (r : ℝ)| < 1 / (q : ℝ) := by
    apply ha.trans_lt
    exact one_div_lt_one_div_of_lt hqr (by nlinarith only [mul_pos (sub_pos.mpr hQ1) hqr])
  have hmult : |(q : ℝ) * t - (r.num : ℝ)| < 1 := by
    have e : (q : ℝ) * (r : ℝ) = (r.num : ℝ) := by
      rw [Rat.cast_def]
      change (q : ℝ) * ((r.num : ℝ) / (q : ℝ)) = (r.num : ℝ)
      field_simp
    rw [← e, ← mul_sub, abs_mul, abs_of_pos hqr]
    rwa [mul_comm, ← lt_div_iff₀ hqr]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hmult
  have hnum0 : 0 ≤ r.num := by
    have hp : (-1 : ℤ) < r.num := by
      exact_mod_cast (show (-1 : ℝ) < (r.num : ℝ) by
        nlinarith only [hhi, mul_nonneg hqr.le ht.1])
    omega
  have hnumq : r.num ≤ q := by
    have hp : r.num < (q : ℤ) + 1 := by
      exact_mod_cast (show (r.num : ℝ) < (q : ℝ) + 1 by
        nlinarith only [hlo, mul_nonneg hqr.le (sub_nonneg.mpr ht.2)])
    omega
  let a := r.num.toNat
  have hAint : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum0
  have hAr : (a : ℝ) = (r.num : ℝ) := by exact_mod_cast hAint
  have haq : a ≤ q := by exact_mod_cast hAint.symm ▸ hnumq
  have habs : r.num.natAbs = a := Int.ofNat_inj.mp
    ((Int.natAbs_of_nonneg hnum0).trans hAint.symm)
  have cp : Nat.Coprime a q := by rw [← habs]; exact r.reduced
  have rend : (r : ℝ) = (a : ℝ) / q := by rw [Rat.cast_def, hAr]
  have hbig : (M : ℝ) ≤ ((Q : ℝ) + 1) * R := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hR).mp (Nat.lt_succ_self Q)).le
  have hbound : |t - (a : ℝ) / q| ≤ radius M R q := by
    rw [← rend]
    apply ha.trans
    unfold radius
    rw [div_le_div_iff₀ (by positivity : 0 < ((Q : ℝ) + 1) * q) (mul_pos hqr hM)]
    nlinarith only [mul_le_mul_of_nonneg_right hbig hqr.le]
  have hgt : R < q := by
    by_contra! h
    exact high (mem_low.mpr ⟨q,a,hq,h,haq,cp,hbound⟩)
  exact ⟨q,a,hgt,(Nat.mul_le_mul_right R hd).trans (Nat.div_mul_le_self M R),haq,cp,hbound⟩

def level (R i : ℕ) : ℕ := min R (2^i)

def shell (M R i : ℕ) : Set ℝ :=
  if i = 0 then low M (level R i) else low M (level R i) \ low M (level R (i - 1))

theorem positive_level {R : ℕ} (hR : 0 < R) (i : ℕ) : 0 < level R i :=
  lt_min hR (by positivity)

theorem level_step (R i : ℕ) : level R i ≤ level R (i + 1) := by
  unfold level
  exact min_le_min le_rfl (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ i))

theorem level_upper_step (R i : ℕ) : level R (i + 1) ≤ 2 * level R i := by
  unfold level
  by_cases h : R ≤ 2^i
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by omega)
  · have hi : 2^i ≤ R := (not_le.mp h).le
    simp only [min_eq_right hi, pow_succ]
    simpa only [mul_comm 2 (2^i)] using (min_le_right R (2^i * 2))

theorem level_top (R : ℕ) : level R (Nat.log 2 R + 1) = R :=
  min_eq_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le

theorem shell_measurable (M R i : ℕ) : MeasurableSet (shell M R i) := by
  unfold shell
  split_ifs
  · exact low_measurable _ _
  · exact (low_measurable _ _).diff (low_measurable _ _)

theorem shell_subset (M R i : ℕ) : shell M R i ⊆ low M (level R i) := by
  unfold shell
  split_ifs
  · intro t ht
    exact ht
  · exact Set.diff_subset

theorem sum_shell_indicators (M R k : ℕ) {X : Type*} [AddCommMonoid X] (f : ℝ → X) (t : ℝ) :
    (∑ i ∈ range (k + 1), (shell M R i).indicator f t) =
      (low M (level R k)).indicator f t := by
  induction k with
  | zero => simp [shell]
  | succ k ih =>
    rw [sum_range_succ, ih]
    have nested : low M (level R k) ⊆ low M (level R (k + 1)) := low_mono (level_step R k)
    have desc : shell M R (k + 1) = low M (level R (k + 1)) \ low M (level R k) := by
      simp [shell]
    rw [desc]
    by_cases h : t ∈ low M (level R k)
    · simp [Set.indicator, h, nested h]
    · by_cases h' : t ∈ low M (level R (k + 1)) <;> simp [Set.indicator, h, h']

theorem shell_effective {M R i q a : ℕ} (hM : 0 < M) (hq : 0 < q)
    (ha : a ≤ q) (hc : Nat.Coprime a q) {t : ℝ} (ht : t ∈ shell M R i) :
    (level R i : ℝ) / 2 ≤ (q : ℝ) * max 1 ((M : ℝ) * |t - (a : ℝ) / q|) := by
  have hMq : (0 : ℝ) < M := by exact_mod_cast hM
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let b := |t - (a : ℝ) / q|
  let e := (q : ℝ) * max 1 ((M : ℝ) * b)
  have qeff : (q : ℝ) ≤ e := by
    unfold e
    simpa using mul_le_mul_of_nonneg_left (le_max_left 1 ((M : ℝ) * b)) hqr.le
  have weff : (q : ℝ) * ((M : ℝ) * b) ≤ e := mul_le_mul_of_nonneg_left (le_max_right _ _) hqr.le
  change (level R i : ℝ) / 2 ≤ e
  cases i with
  | zero =>
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlo : (level R 0 : ℝ) ≤ 1 := by exact_mod_cast (min_le_right R (1 : ℕ))
    linarith
  | succ i =>
    by_contra! h
    have hl : (level R (i + 1) : ℝ) ≤ 2 * (level R i : ℝ) := by
      exact_mod_cast level_upper_step R i
    have he : e ≤ level R i := by linarith
    have hq' : q ≤ level R i := by exact_mod_cast qeff.trans he
    have hb' : b ≤ radius M (level R i) q := by
      apply (le_div_iff₀ (mul_pos hqr hMq)).mpr
      calc
        _ = (q : ℝ) * ((M : ℝ) * b) := by ring
        _ ≤ _ := weff.trans he
    have hprev : t ∈ low M (level R i) := mem_low.mpr ⟨q,a,hq,hq',ha,hc,hb'⟩
    exact ((by simpa [shell] using ht) :
      t ∈ low M (level R (i + 1)) \ low M (level R i)).2 hprev

end

end B13LowSectors

end

section

namespace B13WindowBudgets

open Finset

noncomputable section

def gamma : ℝ := 1 / 38
def eta : ℝ := 1 / 10000
def delta : ℝ := 13 / 512
def beta : ℝ := 35 / 48

theorem choose_power_padding {H : ℕ} (hH : 0 < H) :
    ∃ k : ℕ, 2 * H + 1 ≤ 2^k ∧ 2^k ≤ 4 * H := by
  let k := Nat.log 2 (2 * H) + 1
  refine ⟨k, Nat.lt_pow_succ_log_self (by decide) (2 * H), ?_⟩
  have h := Nat.pow_log_le_self 2 (show 2 * H ≠ 0 by omega)
  change 2 ^ (Nat.log 2 (2 * H) + 1) ≤ 4 * H
  rw [pow_succ]
  omega

theorem log_square_payable :
    ∃ K : ℝ, 0 < K ∧ ∀ n k : ℕ, 0 < n → 2^k ≤ 6 * n →
      ((k : ℝ) + 1)^2 ≤ K * (n : ℝ)^eta := by
  let c : ℝ := (Real.log 6 + Real.log 2 + 20000) / Real.log 2
  have l2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have l6 : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c^2, sq_pos_of_pos hc, ?_⟩
  intro n k hn hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ)^k ≤ 6 * (n : ℝ) := by exact_mod_cast hk
  have hlog := Real.log_le_log (by positivity) hk'
  rw [Real.log_pow, Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hn0.ne'] at hlog
  have hlogn : Real.log (n : ℝ) ≤ 20000 * (n : ℝ)^(1 / 20000 : ℝ) :=
    (Real.log_le_rpow_div (x := (n : ℝ)) hn0.le
      (by norm_num : (0 : ℝ) < 1 / 20000)).trans_eq (by ring)
  have hr1 := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 20000)
  have bound : (k : ℝ) + 1 ≤ c * (n : ℝ)^(1 / 20000 : ℝ) := by
    apply le_of_mul_le_mul_right _ l2
    have eq : (c * (n : ℝ)^(1 / 20000 : ℝ)) * Real.log 2 =
        (Real.log 6 + Real.log 2 + 20000) * (n : ℝ)^(1 / 20000 : ℝ) := by
      unfold c
      field_simp
    rw [eq]
    have hrl := mul_le_mul_of_nonneg_left hr1 (add_nonneg l6.le l2.le)
    nlinarith only [hlog, hlogn, hrl]
  refine (pow_le_pow_left₀ (by positivity) bound 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hn0.le]
  norm_num [eta]

theorem projection_factor_payable :
    ∃ P : ℝ, 0 < P ∧ ∀ n H k : ℕ, 0 < H → H ≤ n → 2^k ≤ 6 * H →
      4 * ((k : ℝ) + 1)^2 * (6 * (4 * (H : ℝ)) + 12 * (1 + 2 * Real.pi * (2^k : ℕ))) ≤
        P * (H : ℝ) * (n : ℝ)^eta := by
  obtain ⟨K, hK, hlog⟩ := log_square_payable
  let B : ℝ := 36 + 144 * Real.pi
  have hB : 0 < B := by unfold B; positivity
  refine ⟨4 * K * B, by positivity, ?_⟩
  intro n H k hH hHn hk
  have hsl := hlog n k (hH.trans_le hHn) (hk.trans (Nat.mul_le_mul_left _ hHn))
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hkr : ((2^k : ℕ) : ℝ) ≤ 6 * H := by exact_mod_cast hk
  have hlin : 6 * (4 * (H : ℝ)) + 12 * (1 + 2 * Real.pi * (2^k : ℕ)) ≤ B * H := by
    unfold B
    nlinarith only [hHr, mul_le_mul_of_nonneg_left hkr Real.pi_pos.le]
  calc
    _ ≤ (4 * (K * (n : ℝ)^eta)) * (B * H) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hsl (by norm_num)) hlin
      · positivity
      · positivity
    _ = _ := by ring

theorem shell_count_sq_payable :
    ∃ K : ℝ, 0 < K ∧ ∀ n R c : ℕ, 0 < n → 0 < R → R ≤ 6 * n →
      c ≤ Nat.log 2 R + 2 → (c : ℝ)^2 ≤ K * (n : ℝ)^eta := by
  obtain ⟨K, hK, hlog⟩ := log_square_payable
  refine ⟨4 * K, by positivity, ?_⟩
  intro n R c hn hR hRN hc
  have hp : 2^(Nat.log 2 R) ≤ 6 * n := (Nat.pow_log_le_self 2 hR.ne').trans hRN
  have bound := hlog n (Nat.log 2 R) hn hp
  have hcr : (c : ℝ) ≤ (Nat.log 2 R : ℝ) + 2 := by exact_mod_cast hc
  have hcr' : (c : ℝ) ≤ 2 * ((Nat.log 2 R : ℝ) + 1) := by
    linarith only [hcr, Nat.cast_nonneg (α := ℝ) (Nat.log 2 R)]
  calc
    _ ≤ (2 * ((Nat.log 2 R : ℝ) + 1))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcr' _
    _ = 4 * ((Nat.log 2 R : ℝ) + 1)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

theorem high_product_budget {N H a b p A B P : ℝ}
    (hN : 0 < N) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (haB : a ≤ A * N^(1 + eta - gamma))
    (hbB : b ≤ B * N^(1 + eta))
    (hpB : p ≤ P * H * N^eta) :
    a * b * p ≤ (A * B * P) * H * N^(2 - gamma + 3 * eta) := by
  calc
    _ ≤ ((A * N^(1 + eta - gamma)) * (B * N^(1 + eta))) * (P * H * N^eta) := by
      gcongr
    _ = (A * B * P) * H * ((N^(1 + eta - gamma) * N^(1 + eta)) * N^eta) := by ring
    _ = _ := by
      rw [← Real.rpow_add hN, ← Real.rpow_add hN]
      congr 1
      ring

private theorem shell_l1_of_sq {N W V g c : ℝ}
    (hN : 0 < N) (hW : 0 ≤ W) (hV : 0 ≤ V) (hc : 0 ≤ c)
    (hs : g^2 ≤ (W * N^(beta + eta))^2 * (V * N^(1 + eta) * c^2)) :
    g ≤ (W * Real.sqrt V) * N^(beta + 1 / 2 + (3 / 2) * eta) * c := by
  apply le_of_sq_le_sq (hs.trans_eq ?_) (by positivity)
  have hpow : ((N^(beta + 1 / 2 + (3 / 2) * eta))^2 : ℝ) =
      (N^(beta + eta))^2 * N^(1 + eta) := by
    rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le, ← Real.rpow_add hN]
    congr 1
    push_cast
    ring
  simp only [mul_pow, Real.sq_sqrt hV, hpow]
  ring

theorem shell_global_l1_of_sq {N H R W A B V E g : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hR : 0 ≤ R)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (_hV : 0 ≤ V) (hE : 0 ≤ E)
    (hvol : V ≤ B * R^2 / H) (hmass : E ≤ A * N^(1 + eta))
    (hs : g^2 ≤ (W * N^(beta + eta))^2 * V * E) :
    g ≤ (W * Real.sqrt (B * A)) * N^(beta + 1 / 2 + (3 / 2) * eta) * R / Real.sqrt H := by
  have hVE : V * E ≤ (B * A) * N^(1 + eta) * (R / Real.sqrt H)^2 := by
    calc
      _ ≤ (B * R^2 / H) * (A * N^(1 + eta)) :=
        mul_le_mul hvol hmass hE (by positivity)
      _ = _ := by rw [div_pow, Real.sq_sqrt hH.le]; ring
  rw [mul_div_assoc]
  exact shell_l1_of_sq hN hW (mul_nonneg hB hA) (by positivity)
    ((by rwa [mul_assoc] at hs : g^2 ≤ (W * N^(beta + eta))^2 * (V * E)).trans
      (mul_le_mul_of_nonneg_left hVE (sq_nonneg _)))

theorem shell_local_l1_of_sq {N H R W A B V E g : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hR : 0 < R)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (_hV : 0 ≤ V) (hE : 0 ≤ E)
    (hvol : V ≤ B / H) (hmass : E ≤ A * N^(1 + eta) / R)
    (hs : g^2 ≤ (W * N^(beta + eta))^2 * V * E) :
    g ≤ (W * Real.sqrt (B * A)) * N^(beta + 1 / 2 + (3 / 2) * eta) / (Real.sqrt H * Real.sqrt R) := by
  have hVE : V * E ≤ (B * A) * N^(1 + eta) * (1 / (Real.sqrt H * Real.sqrt R))^2 := by
    calc
      _ ≤ (B / H) * (A * N^(1 + eta) / R) :=
        mul_le_mul hvol hmass hE (by positivity)
      _ = _ := by rw [div_pow, mul_pow, Real.sq_sqrt hH.le, Real.sq_sqrt hR.le]; ring
  rw [div_eq_mul_one_div]
  exact shell_l1_of_sq hN hW (mul_nonneg hB hA) (by positivity)
    ((by rwa [mul_assoc] at hs : g^2 ≤ (W * N^(beta + eta))^2 * (V * E)).trans
      (mul_le_mul_of_nonneg_left hVE (sq_nonneg _)))

theorem low_product_budget {N H R a b p A B P : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hR : 0 < R)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hP : 0 ≤ P)
    (haB : a ≤ A * N^(beta + 1 / 2 + (3 / 2) * eta) * R / Real.sqrt H)
    (hbB : b ≤ B * N^(beta + 1 / 2 + (3 / 2) * eta) / (Real.sqrt H * Real.sqrt R))
    (hpB : p ≤ P * H * N^eta) :
    a * b * p ≤ (A * B * P) * N^(2 * beta + 1 + 4 * eta) * Real.sqrt R := by
  have hhs : 0 < Real.sqrt H := Real.sqrt_pos.2 hH
  have hrs : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  let q : ℝ := beta + 1 / 2 + (3 / 2) * eta
  change a ≤ A * N^q * R / Real.sqrt H at haB
  change b ≤ B * N^q / (Real.sqrt H * Real.sqrt R) at hbB
  have cancel : R * H / (Real.sqrt H * (Real.sqrt H * Real.sqrt R)) = Real.sqrt R := by
    apply (div_eq_iff (by positivity : Real.sqrt H * (Real.sqrt H * Real.sqrt R) ≠ 0)).2
    calc
      _ = (Real.sqrt R)^2 * (Real.sqrt H)^2 := by rw [Real.sq_sqrt hR.le, Real.sq_sqrt hH.le]
      _ = _ := by ring
  calc
    _ ≤ (A * N^q * R / Real.sqrt H) *
        (B * N^q / (Real.sqrt H * Real.sqrt R)) * (P * H * N^eta) := by
      gcongr
    _ = (A * B * P) * ((N^q * N^q) * N^eta) * (R * H / (Real.sqrt H * (Real.sqrt H * Real.sqrt R))) := by
      field_simp [hhs.ne', hrs.ne']
    _ = (A * B * P) * ((N^q * N^q) * N^eta) * Real.sqrt R := by rw [cancel]
    _ = _ := by
      rw [← Real.rpow_add hN, ← Real.rpow_add hN]
      congr 2
      unfold q
      ring

theorem high_exponent_fits {N : ℝ} (hN : 1 ≤ N) :
    N^(2 - gamma + 3 * eta) ≤ N^(2 - delta) :=
  Real.rpow_le_rpow_of_exponent_le hN (by norm_num [gamma, eta, delta])

theorem low_exponent_fits {N H : ℝ} (hN : 1 ≤ N) (hH : Real.sqrt N ≤ H) :
    N^(2 * beta + 1 + 5 * eta + gamma / 2) ≤ H * N^(2 - delta) := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  calc
    _ ≤ N^(1 / 2 + (2 - delta)) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num [gamma, eta, delta, beta])
    _ = Real.sqrt N * N^(2 - delta) := by rw [Real.rpow_add hn, Real.sqrt_eq_rpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (by positivity)

theorem absorb_radius {N R C K : ℝ} (hN : 0 < N) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hR : R ≤ C * N^gamma) :
    K * N^(2 * beta + 1 + 4 * eta) * Real.sqrt R ≤
      (K * Real.sqrt C) * N^(2 * beta + 1 + 4 * eta + gamma / 2) := by
  calc
    _ ≤ K * N^(2 * beta + 1 + 4 * eta) * (Real.sqrt C * Real.sqrt (N^gamma)) := by
      rw [← Real.sqrt_mul hC]
      gcongr
    _ = (K * Real.sqrt C) * (N^(2 * beta + 1 + 4 * eta) * N^(gamma / 2)) := by
      rw [show Real.sqrt (N^gamma) = N^(gamma/2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
        congr 1
        ring]
      ring
    _ = _ := by rw [← Real.rpow_add hN]

private theorem norm_finset_sum_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖^2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (∑ i ∈ S, f i)) (norm_sum_le S f) (2 : ℕ)
  refine h.trans ?_
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one]
    using sum_mul_sq_le_sq_mul_sq S (fun _ : ι => (1 : ℝ)) (fun i => ‖f i‖)

theorem split_sum_energy {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (high : ι → ℂ) (low : κ → ι → ℂ) {A B : ℝ}
    (hhigh : (∑ j ∈ S, ‖high j‖^2) ≤ A)
    (hlow : ∀ i ∈ R, (∑ j ∈ S, ‖low i j‖^2) ≤ B) :
    (∑ j ∈ S, ‖high j + ∑ i ∈ R, low i j‖^2) ≤ 2 * A + 2 * (R.card : ℝ)^2 * B := by
  have hp (j : ι) :
      ‖high j + ∑ i ∈ R, low i j‖^2 ≤
        2 * (‖high j‖^2 + (R.card : ℝ) * ∑ i ∈ R, ‖low i j‖^2) := by
    have q := TypeTwoDiagonal.sq_triangle (high j + ∑ i ∈ R, low i j) (high j)
    rw [show (high j + ∑ i ∈ R, low i j) - high j = ∑ i ∈ R, low i j by abel] at q
    have h := norm_finset_sum_sq R (fun i => low i j)
    linarith only [q, h]
  calc
    _ ≤ ∑ j ∈ S, 2 * (‖high j‖^2 + (R.card : ℝ) * ∑ i ∈ R, ‖low i j‖^2) :=
      sum_le_sum (fun j _ => hp j)
    _ = 2 * ((∑ j ∈ S, ‖high j‖^2) + (R.card : ℝ) * ∑ i ∈ R, ∑ j ∈ S, ‖low i j‖^2) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, Finset.sum_comm (s := S) (t := R)]
    _ ≤ 2 * (A + (R.card : ℝ) * ∑ _i ∈ R, B) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hhigh (mul_le_mul_of_nonneg_left (sum_le_sum hlow) (Nat.cast_nonneg _)))
        (by norm_num)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem final_energy_budget {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (high : ι → ℂ) (low : κ → ι → ℂ) {N H A B K : ℝ}
    (hN : 1 ≤ N) (hH : Real.sqrt N ≤ H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hcard : (R.card : ℝ)^2 ≤ K * N^eta)
    (hhigh : (∑ j ∈ S, ‖high j‖^2) ≤ A * H * N^(2 - gamma + 3 * eta))
    (hlow : ∀ i ∈ R, (∑ j ∈ S, ‖low i j‖^2) ≤ B * N^(2 * beta + 1 + 4 * eta + gamma / 2)) :
    (∑ j ∈ S, ‖high j + ∑ i ∈ R, low i j‖^2) ≤ 2 * (A + K * B) * H * N^(2 - delta) := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hH0 : 0 ≤ H := (Real.sqrt_nonneg _).trans hH
  have hh := mul_le_mul_of_nonneg_left (high_exponent_fits hN) (mul_nonneg hA hH0)
  have hlow' : (R.card : ℝ)^2 * (B * N^(2 * beta + 1 + 4 * eta + gamma / 2)) ≤
      (K * B) * H * N^(2 - delta) := calc
    _ ≤ (K * N^eta) * (B * N^(2 * beta + 1 + 4 * eta + gamma / 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (K * B) * N^(2 * beta + 1 + 5 * eta + gamma / 2) := by
      calc
        _ = (K * B) * (N^eta * N^(2 * beta + 1 + 4 * eta + gamma / 2)) := by ring
        _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
    _ ≤ (K * B) * (H * N^(2 - delta)) :=
      mul_le_mul_of_nonneg_left (low_exponent_fits hN hH) (mul_nonneg hK hB)
    _ = _ := by ring
  apply (split_sum_energy S R high low hhigh hlow).trans
  linarith only [hh, hlow']

end

end B13WindowBudgets

end

section

open Finset MeasureTheory GoldbachTransitionSquare TypeTwoDiagonal
open B13ShortFreeze

namespace B13SpectrumBounds

noncomputable section

theorem cast_floor_ge_half {x : ℝ} (h : 1 ≤ x) :
    x ≤ 2 * (⌊x⌋₊ : ℕ) := by
  have f : (1 : ℝ) ≤ (⌊x⌋₊ : ℕ) := by
    exact_mod_cast Nat.floor_pos.mpr h
  linarith only [Nat.lt_floor_add_one x, f]

theorem deep_rational_offset {n u q a : ℕ} (hn : 0 < n) (hnu : n ≤ u) (hus : u ≤ 5 * n)
    (hq : 0 < q) (hqn : (q : ℝ) ≤ (n : ℝ) ^ (1 / 38 : ℝ)) (ha : a ≤ q)
    (hc : Nat.Coprime a q) {t : ℝ} (hd : t ∈ deep u) :
    (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (q : ℝ) * |t - (a : ℝ) / q| := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnl : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hur : (0 : ℝ) < u := by exact_mod_cast hn.trans_le hnu
  have hnu' : (n : ℝ) ≤ u := by exact_mod_cast hnu
  have hus' : (u : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast hus
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let B := cutoffB u
  let W := 256 * B * (Nat.log 2 (u + 2))^2
  have hB : q ≤ B := by
    refine Nat.le_floor ?_
    exact hqn.trans ((Real.rpow_le_rpow_of_exponent_le hnl (by norm_num)).trans
      (Real.rpow_le_rpow hnr.le hnu' (by norm_num)))
  have hBfloor : (u : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (B : ℝ) :=
    cast_floor_ge_half (Real.one_le_rpow (hnl.trans hnu') (by norm_num))
  have hlog : 0 < Nat.log 2 (u + 2) := Nat.log_pos (by decide) (by omega)
  have hWB : 256 * B ≤ W := Nat.le_mul_of_pos_right _ (pow_pos hlog 2)
  have hWr : 128 * (u : ℝ) ^ (1 / 3 : ℝ) ≤ W := by
    have h : 256 * (B : ℝ) ≤ W := by exact_mod_cast hWB
    linarith only [hBfloor, h]
  have hoff : (W : ℝ) / ((q : ℝ) * u) < |t - (a : ℝ) / q| := by
    by_contra! h
    exact hd ⟨q, a, hq, hB, ha, hc, h⟩
  have e0 : (u : ℝ) ^ (1 / 3 : ℝ) / u = (u : ℝ) ^ (-(2 / 3 : ℝ)) := by
    calc
      _ = (u : ℝ) ^ (1/3:ℝ) / (u : ℝ) ^ (1:ℝ) := by rw [Real.rpow_one]
      _ = (u : ℝ) ^ (1/3-1:ℝ) := (Real.rpow_sub hur _ _).symm
      _ = _ := by norm_num
  have e : 128 * (u : ℝ) ^ (-(2 / 3 : ℝ)) = 128 * (u : ℝ) ^ (1 / 3 : ℝ) / u := by
    rw [mul_div_assoc, e0]
  have work : 128 * (u : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (q : ℝ) * |t - (a : ℝ) / q| := by
    rw [e]
    apply (div_le_iff₀ hur).mpr
    have hf := (div_lt_iff₀ (mul_pos hqr hur)).mp hoff
    nlinarith only [hf, hWr]
  have hm : (5 * (n : ℝ)) ^ (-(2 / 3 : ℝ)) ≤ (u : ℝ) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hur hus' (by norm_num)
  have hc5 : (1 / 5 : ℝ) ≤ (5 : ℝ) ^ (-(2 / 3 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5)
      (by norm_num : (-1 : ℝ) ≤ -(2 / 3 : ℝ))
    rw [Real.rpow_neg_one] at h
    simpa only [one_div] using h
  have hy : 0 ≤ (n : ℝ)^(-(2/3:ℝ)) := by positivity
  calc
    _ ≤ 128 * ((1 / 5 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) := by linarith only [hy]
    _ ≤ 128 * ((5 : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (-(2 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc5 hy) (by norm_num)
    _ = 128 * (5 * (n : ℝ)) ^ (-(2 / 3 : ℝ)) := by rw [Real.mul_rpow (by norm_num) hnr.le]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by norm_num)).trans work

theorem right_on_low_deep : ∃ C : ℝ, 0 < C ∧ ∀ n p u N M R : ℕ, 0 < n →
    n ≤ p → p ≤ N → N ≤ 3 * n → n ≤ u → u ≤ 5 * n →
    4 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ M → (R : ℝ) ≤ (n : ℝ) ^ (1 / 38 : ℝ) →
    ∀ t ∈ B13LowSectors.low M R ∩ deep u,
      ‖frozenSpectrum N true p t‖ ≤ C * (n : ℝ) ^ (35 / 48 + 1 / 10000 : ℝ) := by
  refine ⟨216 * (40001 : ℝ)^4, by positivity, ?_⟩
  intro n p u N M R hn hnp hpN hN hnu hu hM hR t ht
  obtain ⟨q,a,hq,hqR,ha,hcop,hw⟩ := B13LowSectors.mem_low.mp ht.1
  let β := t - (a : ℝ) / q
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hn.trans_le hnp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hn.trans_le hnp
  have hnp' : (n : ℝ) ≤ p := by exact_mod_cast hnp
  have hps : (p : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hpN.trans hN
  have hM' : (0 : ℝ) < M := (by positivity : 0 < 4 * (n : ℝ)^(1/2:ℝ)).trans_le hM
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqbase : (q : ℝ) ≤ (n : ℝ)^(1/38:ℝ) :=
    (by exact_mod_cast hqR : (q : ℝ) ≤ R).trans hR
  have hqu : (q : ℝ) ≤ (p : ℝ)^(1/38:ℝ) :=
    hqbase.trans (Real.rpow_le_rpow hn'.le hnp' (by norm_num))
  have hlower := deep_rational_offset hn hnu hu hq hqbase ha hcop ht.2
  change (n : ℝ)^(-(2/3:ℝ)) ≤ (q : ℝ) * |β| at hlower
  have hβ : β ≠ 0 := by
    intro he
    rw [he, abs_zero, mul_zero] at hlower
    exact (not_le_of_gt (Real.rpow_pos_of_pos hn' _) hlower)
  have hβlo : (p : ℝ)^(-(2/3:ℝ)) ≤ (q : ℝ) * |β| :=
    (Real.rpow_le_rpow_of_nonpos hn' hnp' (by norm_num)).trans hlower
  let e : ℝ := 1 / 38 - 1 / 2
  have he : e ≤ 0 := by norm_num [e]
  have hβupper : (q : ℝ) * |β| ≤ (R : ℝ) / M := by
    change |β| ≤ (R : ℝ) / ((q : ℝ) * M) at hw
    have h := (le_div_iff₀ (mul_pos hqr hM')).mp hw
    apply (le_div_iff₀ hM').mpr
    calc
      _ = |β| * ((q : ℝ) * M) := by ring
      _ ≤ _ := h
  have hconst : (1 / 4 : ℝ) ≤ (3 : ℝ)^e := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show (-1 : ℝ) ≤ e by norm_num [e])
    rw [Real.rpow_neg_one] at h
    exact (by norm_num : (1 / 4 : ℝ) ≤ (3 : ℝ)⁻¹).trans h
  have hβhi : (q : ℝ) * |β| ≤ (p : ℝ)^e := by
    calc
      _ ≤ (R : ℝ) / M := hβupper
      _ ≤ (n : ℝ)^(1/38:ℝ) / (4 * (n : ℝ)^(1/2:ℝ)) := by gcongr
      _ = (1 / 4 : ℝ) * (n : ℝ)^e := by
        dsimp [e]
        rw [Real.rpow_sub hn']
        ring
      _ ≤ (3 : ℝ)^e * (n : ℝ)^e := mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (3 * (n : ℝ))^e := (Real.mul_rpow (by norm_num) hn'.le).symm
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hp' hps he
  have hraw := B13RightGeometry.right_band_low_rational p q (hn.trans_le hnp) hq (a : ℤ)
    β hβ hqu hβlo hβhi
  have phasePoint : ((a : ℤ) : ℝ) / q + β = t := by unfold β; push_cast; ring
  rw [phasePoint] at hraw
  simp only [frozenSpectrum_eq hpN, if_true, topCutoff, cutoffU, cutoffB]
  apply hraw.trans
  have hlog : 1 + Real.log (p : ℝ) ≤ 40001 * (p : ℝ)^(1/40000:ℝ) := by
    have h := Real.log_le_rpow_div (x := (p : ℝ)) hp'.le (by norm_num : (0 : ℝ) < 1/40000)
    have h1 := Real.one_le_rpow hp1 (by norm_num : (0 : ℝ) ≤ 1/40000)
    linarith only [h, h1]
  have hlog0 : 0 ≤ 1 + Real.log (p : ℝ) := by linarith only [Real.log_nonneg hp1]
  calc
    _ ≤ 72 * (p : ℝ)^(35/48:ℝ) * (40001 * (p : ℝ)^(1/40000:ℝ))^4 := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog 4) (by positivity)
    _ = 72 * (40001 : ℝ)^4 * (p : ℝ)^(35/48 + 1/10000:ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp'.le]
      have hg : (1/40000:ℝ) * ↑(4 : ℕ) = 1/10000 := by norm_num
      rw [hg, Real.rpow_add hp']
      ring
    _ ≤ 72 * (40001 : ℝ)^4 * (3 * (n : ℝ))^(35/48 + 1/10000:ℝ) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp'.le hps (by norm_num)) (by positivity)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hn'.le]
      have k : (3 : ℝ)^(35/48 + 1/10000:ℝ) ≤ 3 := by
        have x := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (by norm_num : (35/48 + 1/10000:ℝ) ≤ 1)
        simpa only [Real.rpow_one] using x
      nlinarith only [mul_le_mul_of_nonneg_right k
        (show 0 ≤ (n : ℝ)^(35/48 + 1/10000:ℝ) by positivity)]

end

end B13SpectrumBounds

end

section

namespace B13LowProjection

open Finset MeasureTheory TypeTwoDiagonal B13LocalProjection B13WindowBudgets

noncomputable section

private theorem volume_cell_inter_le (M i : ℕ) (hM : 0 < M) (s : Set ℝ) :
    (volume (cell M i ∩ s)).toReal ≤ 1/(M : ℝ) := by
  have hcell : volume (cell M i) = ENNReal.ofReal (1/(M : ℝ)) := by
    unfold cell
    rw [Real.volume_Ioc]
    congr 1
    ring
  have h := ENNReal.toReal_mono (by rw [hcell]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_left : volume (cell M i ∩ s) ≤ volume (cell M i))
  rw [hcell, ENNReal.toReal_ofReal (by positivity)] at h
  exact h

theorem low_sector_projection
    (n M N k : ℕ) (hn : 0 < n) (hM : 0 < M)
    (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B)
    (s : Set ℝ) (hs : MeasurableSet s) (hsub : s ⊆ Set.Ioc 0 1)
    (τ : ℝ → ℕ) (hτ : Measurable τ) (S : Finset ℕ) (hS : S ⊆ range (2^k))
    (r C E D K P : ℝ) (hr : 0 < r) (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hrcap : r ≤ C * (n : ℝ)^gamma)
    (hvol : (volume s).toReal ≤ 4*r^2/(M : ℝ))
    (hmass : (∫ t, ‖A t‖^2 ∂unitMeasure) ≤ E*(n : ℝ)^(1+eta))
    (hcellmass : ∀ i ∈ range M, (∫ t in cell M i ∩ s, ‖A t‖^2) ≤ D*(n : ℝ)^(1+eta)/r)
    (hpoint : ∀ t ∈ s, ‖B t‖ ≤ K*(n : ℝ)^(beta+eta))
    (hprojection : 4 * ((k : ℝ)+1)^2 * (6*(M : ℝ)+12*(1+2*Real.pi*(2^k : ℕ))) ≤
      P*(M : ℝ)*(n : ℝ)^eta) :
    (∑ j ∈ S, ‖movingCoefficient (s.indicator (fun t => A t * B t)) τ N j‖^2) ≤
      (K*Real.sqrt (4*E))*(K*Real.sqrt D)*P*Real.sqrt C *
        (n : ℝ)^(2*beta+1+4*eta+gamma/2) := by
  let f := s.indicator (fun t => A t * B t)
  let a (t : ℝ) := Real.sqrt ‖f t‖
  let W := K*(n : ℝ)^(beta+eta)
  let X := (n : ℝ)^(beta+1/2+(3/2)*eta)
  let Xg := (K*Real.sqrt (4*E))*X*r/Real.sqrt (M : ℝ)
  let Xc := (K*Real.sqrt D)*X/(Real.sqrt (M : ℝ)*Real.sqrt r)
  let L := 4 * ((k : ℝ)+1)^2 * (6*(M : ℝ)+12*(1+2*Real.pi*(2^k : ℕ)))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have ha (t : ℝ) : 0 ≤ a t := Real.sqrt_nonneg _
  have hW : 0 ≤ W := by unfold W; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hXc : 0 ≤ Xc := by unfold Xc X; positivity
  have hfInt : Integrable f unitMeasure := (continuous_unit_integrable (hA.mul hB)).indicator hs
  have heq (t : ℝ) : a t^2 = ‖f t‖ := Real.sq_sqrt (norm_nonneg _)
  have hmeas : Measurable a :=
    Real.continuous_sqrt.measurable.comp (((hA.mul hB).measurable.indicator hs).norm)
  have hLp : MemLp a 2 unitMeasure := by
    apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
    convert hfInt.norm using 1
    funext t
    rw [Real.norm_eq_abs, abs_of_nonneg (ha t), heq t]
  have hdom (t : ℝ) : ‖f t‖ ≤ a t * a t := by rw [← pow_two, heq t]
  have hind : (fun t => a t^2) = s.indicator (fun t => ‖A t*B t‖) := by
    funext t
    rw [heq]
    by_cases ht : t∈s <;> simp [f,ht]
  have global_eq : (∫ t, a t^2 ∂unitMeasure) = ∫ t in s, ‖A t*B t‖ := by
    rw [hind, integral_indicator hs, unitMeasure, Measure.restrict_restrict_of_subset hsub]
  have cell_eq (i : ℕ) : (∫ t in cell M i, a t^2) = ∫ t in cell M i ∩ s, ‖A t*B t‖ := by
    rw [hind, integral_indicator hs, Measure.restrict_restrict hs, Set.inter_comm s]
  have hmass_s : (∫ t in s, ‖A t‖^2) ≤ E*(n : ℝ)^(1+eta) := by
    apply le_trans _ hmass
    exact setIntegral_mono_set (continuous_unit_integrable (hA.norm.pow 2))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have globalL1 : (∫ t, a t^2 ∂unitMeasure) ≤ Xg := by
    rw [global_eq]
    exact shell_global_l1_of_sq hn' hM' hr.le hK hE (by norm_num : (0 : ℝ) ≤ 4)
      ENNReal.toReal_nonneg (integral_nonneg fun _ => sq_nonneg _) hvol hmass_s
      (restricted_cauchy hs hsub hA hB W hW hpoint)
  have localL1 (i : ℕ) (hi : i∈range M) : (∫ t in cell M i, a t^2) ≤ Xc := by
    rw [cell_eq]
    have hcell : MeasurableSet (cell M i ∩ s) := measurableSet_Ioc.inter hs
    have hunit : cell M i ∩ s ⊆ Set.Ioc 0 1 := Set.inter_subset_right.trans hsub
    have hpb : ∀ t ∈ cell M i ∩ s, ‖B t‖ ≤ W := fun t ht => hpoint t ht.2
    have hm := volume_cell_inter_le M i hM s
    have h := shell_local_l1_of_sq hn' hM' hr hK hD (by norm_num : (0 : ℝ) ≤ 1)
      ENNReal.toReal_nonneg (integral_nonneg fun _ => sq_nonneg _) hm (hcellmass i hi)
      (restricted_cauchy hcell hunit hA hB W hW hpb)
    simpa only [one_mul] using h
  have hproj : (∑ j ∈ S, ‖movingCoefficient f τ N j‖^2) ≤
      (∫ t, a t^2 ∂unitMeasure) * Xc * L :=
    moving_projection_bound hM N k f hfInt τ hτ S hS a a ha ha hLp hLp hdom Xc localL1
  have hcalc := low_product_budget hn' hM' hr
    (integral_nonneg fun _ => sq_nonneg _) hXc hL
    (show 0 ≤ K*Real.sqrt (4*E) by positivity)
    (show 0 ≤ K*Real.sqrt D by positivity) hP globalL1 le_rfl hprojection
  exact hproj.trans (hcalc.trans (absorb_radius hn' hC (by positivity) hrcap))

end
end B13LowProjection

end

section

namespace B13HighProjection

open Finset MeasureTheory TypeTwoDiagonal B13LocalProjection B13WindowBudgets

noncomputable section

theorem continuous_norm_memLp (A : ℝ → ℂ) (hA : Continuous A) :
    MemLp (fun t => ‖A t‖) 2 unitMeasure := by
  apply (memLp_two_iff_integrable_sq_norm hA.norm.aestronglyMeasurable).mpr
  have hc : Continuous (fun t => ‖A t‖ ^ (2 : ℕ)) := by fun_prop
  simpa only [norm_norm] using (continuous_unit_integrable hc)

theorem indicator_norm_memLp {s : Set ℝ} (hs : MeasurableSet s) (A : ℝ → ℂ) (hA : Continuous A) :
    MemLp (fun t => ‖s.indicator A t‖) 2 unitMeasure := by
  have eq : (fun t => ‖s.indicator A t‖) = s.indicator (fun t => ‖A t‖) := by
    funext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [eq]
  exact (continuous_norm_memLp A hA).indicator hs.nullMeasurableSet

theorem indicator_norm_sq_setIntegral {s : Set ℝ} (hs : MeasurableSet s)
    (u : Set ℝ) (A : ℝ → ℂ) :
    (∫ t in u, ‖s.indicator A t‖^2) = ∫ t in u ∩ s, ‖A t‖^2 := by
  have eq : (fun t => ‖s.indicator A t‖^2) = s.indicator (fun t => ‖A t‖^2) := by
    funext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [eq, integral_indicator hs, Measure.restrict_restrict hs, Set.inter_comm]

theorem high_cells_budget_of_radius {n R D a : ℝ} (hn : 0 < n) (hD : 0 ≤ D)
    (hR : n^gamma / 2 ≤ R) (ha : a ≤ D * n^(1 + eta) / R) :
    a ≤ (2 * D) * n^(1 + eta - gamma) := by
  have hR0 : 0 < n^gamma / 2 := by positivity
  calc
    _ ≤ D * n^(1 + eta) / R := ha
    _ ≤ D * n^(1 + eta) / (n^gamma / 2) :=
      div_le_div_of_nonneg_left (by positivity) hR0 hR
    _ = (2 * D) * n^(1 + eta - gamma) := by
      rw [Real.rpow_sub hn]
      ring

theorem high_moving_energy {M : ℕ} (hM : 0 < M) (N k : ℕ)
    {s : Set ℝ} (hs : MeasurableSet s) (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B)
    (threshold : ℝ → ℕ) (hthreshold : Measurable threshold)
    (S : Finset ℕ) (hS : S ⊆ range (2^k)) {n H D E P : ℝ} (hn : 0 < n)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hLeft : ∀ i ∈ range M, (∫ t in cell M i ∩ s, ‖A t‖^2) ≤ D * n^(1 + eta - gamma))
    (hRight : (∫ t, ‖B t‖^2 ∂unitMeasure) ≤ E * n^(1 + eta))
    (hP : 4 * ((k : ℝ) + 1)^2 * (6 * M + 12 * (1 + 2 * Real.pi * (2^k : ℕ))) ≤ P * H * n^eta) :
    (∑ j ∈ S, ‖movingCoefficient (s.indicator (fun t => A t * B t)) threshold N j‖^2) ≤
      (D * E * P) * H * n^(2 - gamma + 3 * eta) := by
  let f := s.indicator (fun t => A t * B t)
  let a := fun t => ‖s.indicator A t‖
  let b := fun t => ‖B t‖
  have hfInt : Integrable f unitMeasure := (continuous_unit_integrable (hA.mul hB)).indicator hs
  have hdom (t : ℝ) : ‖f t‖ ≤ a t * b t := by
    by_cases ht : t ∈ s <;> simp [f, a, b, ht]
  have hcell (i : ℕ) (hi : i ∈ range M) :
      (∫ t in cell M i, a t^2) ≤ D * n^(1 + eta - gamma) := by
    change (∫ t in cell M i, ‖s.indicator A t‖^2) ≤ _
    rw [indicator_norm_sq_setIntegral hs]
    exact hLeft i hi
  have h := moving_projection_bound hM N k f hfInt threshold hthreshold S hS a b
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (indicator_norm_memLp hs A hA) (continuous_norm_memLp B hB) hdom _ hcell
  refine h.trans ?_
  let p : ℝ := 4 * ((k : ℝ) + 1)^2 * (6 * M + 12 * (1 + 2 * Real.pi * (2^k : ℕ)))
  have hp : 0 ≤ p := by unfold p; positivity
  change (∫ t, ‖B t‖^2 ∂unitMeasure) * (D * n^(1 + eta - gamma)) * p ≤ _
  rw [mul_comm (∫ t, ‖B t‖^2 ∂unitMeasure)]
  exact high_product_budget hn (by positivity)
    (integral_nonneg fun _ => sq_nonneg _) hp hD hE le_rfl hRight hP

theorem high_moving_energy_of_radius {M : ℕ} (hM : 0 < M) (N k : ℕ)
    {s : Set ℝ} (hs : MeasurableSet s) (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B)
    (threshold : ℝ → ℕ) (hthreshold : Measurable threshold)
    (S : Finset ℕ) (hS : S ⊆ range (2^k)) {n H R D E P : ℝ} (hn : 0 < n)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hR : n^gamma / 2 ≤ R)
    (hLeft : ∀ i ∈ range M, (∫ t in cell M i ∩ s, ‖A t‖^2) ≤ D * n^(1 + eta) / R)
    (hRight : (∫ t, ‖B t‖^2 ∂unitMeasure) ≤ E * n^(1 + eta))
    (hP : 4 * ((k : ℝ) + 1)^2 * (6 * M + 12 * (1 + 2 * Real.pi * (2^k : ℕ))) ≤ P * H * n^eta) :
    (∑ j ∈ S, ‖movingCoefficient (s.indicator (fun t => A t * B t)) threshold N j‖^2) ≤
      ((2 * D) * E * P) * H * n^(2 - gamma + 3 * eta) := by
  apply high_moving_energy hM N k hs A B hA hB threshold hthreshold S hS hn
    (mul_nonneg (by norm_num) hD) hE _ hRight hP
  intro i hi
  exact high_cells_budget_of_radius hn hD hR (hLeft i hi)

end

end B13HighProjection

end

section

open Finset MeasureTheory GoldbachTransitionSquare TypeTwoDiagonal
open B13LocalProjection B13LowSectors B13ShortFreeze
open B13LeftOverlap
open B13WindowBudgets

namespace B13ExactProof

noncomputable section

def supportAt (u : ℕ) : Set ℝ := deep u ∩ Set.Ioc 0 1

def highRegion (M R u : ℕ) : Set ℝ := (low M R)ᶜ ∩ supportAt u

def lowRegion (M R u i : ℕ) : Set ℝ := shell M R i ∩ supportAt u

def shellIndices (R : ℕ) : Finset ℕ := range (Nat.log 2 R + 2)

theorem supportAt_measurable (u : ℕ) : MeasurableSet (supportAt u) :=
  (wide_measurable _ _ _).compl.inter measurableSet_Ioc

theorem highRegion_measurable (M R u : ℕ) : MeasurableSet (highRegion M R u) :=
  (low_measurable _ _).compl.inter (supportAt_measurable _)

theorem lowRegion_measurable (M R u i : ℕ) : MeasurableSet (lowRegion M R u i) :=
  (shell_measurable _ _ _).inter (supportAt_measurable _)

private theorem nested_indicator (s b : Set ℝ) (f : ℝ → ℂ) :
    (s ∩ b).indicator f = s.indicator (b.indicator f) := by
  funext t
  by_cases hs : t ∈ s <;> by_cases hb : t ∈ b <;> simp [Set.indicator, hs, hb]

theorem sector_partition (M R u : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    (highRegion M R u).indicator f t +
        (∑ i ∈ shellIndices R, (lowRegion M R u i).indicator f t) =
      (supportAt u).indicator f t := by
  simp only [highRegion, lowRegion, shellIndices, nested_indicator]
  rw [sum_shell_indicators M R (Nat.log 2 R + 1), level_top]
  by_cases h : t ∈ low M R <;> simp [Set.indicator, h]

theorem frozen_coefficient_partition {n lo hi N : ℕ} (M R : ℕ)
    (j : ℕ) (hj : j ∈ Icc lo hi)
    (threshold : ℝ → ℕ) (ht : Measurable threshold)
    (active : ∀ i ∈ Icc lo hi, ∀ t, threshold t ≤ 2*i ↔ t ∈ deep (n+2*i)) :
    let p := n + 2 * lo
    let u := n + 2 * hi
    let f := fun t => frozenSpectrum N false p t * frozenSpectrum N true p t
    frozenCoefficient N p (n + 2*j) =
      movingCoefficient ((highRegion M R u).indicator f) threshold n (2*j) +
        ∑ i ∈ shellIndices R, movingCoefficient ((lowRegion M R u i).indicator f) threshold n (2*j) := by
  intro p u f
  have hf : Integrable f unitMeasure := continuous_unit_integrable
    ((frozenSpectrum_continuous _ _ _).mul (frozenSpectrum_continuous _ _ _))
  have hHi : hi ∈ Icc lo hi := mem_Icc.mpr ⟨(mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2, le_rfl⟩
  have actual : frozenCoefficient N p (n+2*j) = movingCoefficient f threshold n (2*j) :=
    coefficient_eq_threshold_integral (active j hj) f
  rw [actual]
  have restricted : movingCoefficient f threshold n (2*j) =
      movingCoefficient ((supportAt u).indicator f) threshold n (2*j) := by
    unfold movingCoefficient
    apply integral_congr_ae
    have inner : ∀ᵐ t ∂unitMeasure, t ∈ Set.Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [inner] with t ht01
    by_cases h : threshold t ≤ 2*j
    · have hhi : threshold t ≤ 2*hi := h.trans (Nat.mul_le_mul_left 2 (mem_Icc.mp hj).2)
      have hmem : t ∈ supportAt u := ⟨(active hi hHi t).mp hhi, ht01⟩
      simp [h, Set.indicator_of_mem hmem]
    · simp [h]
  rw [restricted]
  have hp : (supportAt u).indicator f =
      fun t => (highRegion M R u).indicator f t +
        ∑ i ∈ shellIndices R, (lowRegion M R u i).indicator f t :=
    funext fun t => (sector_partition M R u f t).symm
  rw [hp, movingCoefficient_add (hf.indicator (highRegion_measurable _ _ _))
    (integrable_finsetSum _ (fun i _ => hf.indicator (lowRegion_measurable _ _ _ _))) ht,
    movingCoefficient_sum _ _ (fun i _ => hf.indicator (lowRegion_measurable _ _ _ _)) ht]

theorem rationalCutoff_facts {n : ℕ} (hn : 0 < n) :
    0 < localOverlapRadius n ∧ localOverlapRadius n ≤ n ∧
    (localOverlapRadius n : ℝ) ≤ (n : ℝ)^(1/38:ℝ) ∧
    (n : ℝ)^(1/38:ℝ) ≤ 2 * (localOverlapRadius n : ℝ) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.one_le_rpow hnr (by norm_num : (0 : ℝ) ≤ 1/38)
  have hr : (localOverlapRadius n : ℝ) ≤ (n : ℝ)^(1/38:ℝ) := Nat.floor_le (by positivity)
  have hpow : (n : ℝ)^(1/38:ℝ) ≤ n := by
    have h := Real.rpow_le_rpow_of_exponent_le hnr (by norm_num : (1/38:ℝ) ≤ 1)
    simpa only [Real.rpow_one] using h
  exact ⟨Nat.floor_pos.mpr h, by exact_mod_cast hr.trans hpow, hr,
    B13SpectrumBounds.cast_floor_ge_half h⟩

theorem half_width_ge_sqrt {n H : ℕ} (h : n ≤ H^2) : Real.sqrt (n : ℝ) ≤ H := by
  have hr : (n : ℝ) ≤ (H : ℝ)^2 := by exact_mod_cast h
  simpa only [Real.sqrt_sq (Nat.cast_nonneg H)] using Real.sqrt_le_sqrt hr

theorem region_volume {M R u i : ℕ} (hM : 0 < M) :
    (volume (lowRegion M R u i)).toReal ≤ 4 * (level R i : ℝ)^2 / M := by
  have subset : lowRegion M R u i ⊆ low M (level R i) :=
    fun _ ht => shell_subset _ _ _ ht.1
  have bound := (measure_mono subset).trans (low_volume (R := level R i) hM)
  rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (level R i : ℝ)^2 / M)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top bound

theorem scaled_radius {M R q : ℕ} (hM : 0 < M) (hq : 0 < q) {b : ℝ}
    (hb : |b| ≤ radius M R q) : (q : ℝ) * (M : ℝ) * |b| ≤ R := by
  have hm' : (0 : ℝ) < M := by exact_mod_cast hM
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := (le_div_iff₀ (mul_pos hq' hm')).mp hb
  nlinarith only [h]

private def anchorCondition (n M r q a : ℕ) (t : ℝ) : Prop :=
  let R := localOverlapRadius n
  let β := t - (a : ℝ) / q
  (r = R ∧ r ≤ q ∧ q * r ≤ M ∧ (q : ℝ)*(M : ℝ)*|β| ≤ r) ∨
  (r ≤ R ∧ q ≤ r ∧ (q : ℝ)*(M : ℝ)*|β| ≤ r ∧
    (r : ℝ)/2 ≤ (q : ℝ)*max 1 ((M : ℝ)*|β|))

theorem left_regions_mass : ∃ D : ℝ, 0 < D ∧ ∀ n p N M u : ℕ,
    2^64 ≤ n → n ≤ p → p ≤ N → N ≤ 3*n → 4*Real.sqrt (n:ℝ) ≤ M →
    let R := localOverlapRadius n
    let A := frozenSpectrum N false p
    (∀ i ∈ range M, (∫ t in cell M i ∩ highRegion M R u, ‖A t‖^2) ≤
      D*(n:ℝ)^(1+1/10000:ℝ)/R) ∧
    (∀ j i : ℕ, i ∈ range M →
      (∫ t in cell M i ∩ lowRegion M R u j, ‖A t‖^2) ≤
        D*(n:ℝ)^(1+1/10000:ℝ)/(level R j : ℝ)) := by
  obtain ⟨D,hD,massBound⟩ := firstBand_angular_mass_rational_cell
  refine ⟨D,hD,?_⟩
  intro n p N M u hn hnp hpN hN grid R A
  have hnpos : 0 < n := (by decide : 0 < (2^64:ℕ)).trans_le hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  obtain ⟨hR, hRn, hRpow, _⟩ := rationalCutoff_facts hnpos
  have hroot : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  have hMR : (0 : ℝ) < M := (by positivity : 0 < 4 * Real.sqrt (n:ℝ)).trans_le grid
  have hM : 0 < M := by exact_mod_cast hMR
  have hRM : localOverlapRadius n ≤ M := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/38:ℝ) ≤ 1/2)
    rw [← Real.sqrt_eq_rpow] at hpow
    have rootLe : Real.sqrt (n : ℝ) ≤ (M : ℝ) := by linarith only [grid, hroot.le]
    have typed : (localOverlapRadius n : ℝ) ≤ (M : ℝ) := hRpow.trans (hpow.trans rootLe)
    exact_mod_cast typed
  have density (s : Set ℝ) (hs : MeasurableSet s) (i r : ℕ) (hr : 0 < r)
      (anchor : ∀ t ∈ cell M i ∩ s, ∃ q a : ℕ, 0 < q ∧ Nat.Coprime a q ∧
        anchorCondition n M r q a t) :
      (∫ t in cell M i ∩ s, ‖A t‖^2) ≤ D*(n:ℝ)^(1+1/10000:ℝ)/(r : ℝ) := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rcases Set.eq_empty_or_nonempty (cell M i ∩ s) with empty | ⟨t, ht⟩
    · simp only [empty, Measure.restrict_empty, integral_zero_measure]
      positivity
    · obtain ⟨q,a,hq,hc,cond⟩ := anchor t ht
      let β := t - (a : ℝ) / q
      let l := (i : ℝ) / M
      let u := ((i : ℝ) + 1) / M
      have hc' : Int.gcd (q : ℤ) (a : ℤ) = 1 := by
        rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_comm]
        exact hc.gcd_eq_one
      have hu : u-l ≤ 1/(M:ℝ) := by unfold u l; rw [add_div]; linarith
      have point : ((a : ℤ) : ℝ) / q + β = t := by unfold β; push_cast; ring
      have ap : ((a : ℤ) : ℝ)/q + β ∈ Set.Icc l u := by
        rw [point]
        exact ⟨ht.1.1.le, ht.1.2⟩
      have raw := massBound n p M hn hnp (hpN.trans hN) grid (cell M i ∩ s)
        (measurableSet_Ioc.inter hs) l u Set.inter_subset_left hu (a : ℤ) q β r hq hc' ap hr'
      have hcase : ((r : ℝ) = (localOverlapRadius n : ℝ) ∧ (r : ℝ) ≤ q ∧
          (q : ℝ)*(r : ℝ) ≤ M ∧ (q : ℝ)*(M : ℝ)*|β| ≤ r) ∨
          ((r : ℝ) ≤ localOverlapRadius n ∧ (q : ℝ) ≤ r ∧ (q : ℝ)*(M : ℝ)*|β| ≤ r ∧
            (r : ℝ)/2 ≤ (q : ℝ)*max 1 ((M : ℝ)*|β|)) := by
        rcases cond with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
        · exact Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, h4⟩
        · exact Or.inr ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3, h4⟩
      simpa only [A, frozenSpectrum_eq hpN, Bool.false_eq_true, ite_false] using raw hcase
  constructor
  · intro i _
    apply density (highRegion M R u) (highRegion_measurable _ _ _) i R hR
    intro t ht
    have hu : t ∈ Set.Icc 0 1 := ⟨ht.2.2.2.1.le, ht.2.2.2.2⟩
    obtain ⟨q,a,hq,hqm,hab,hc,hb⟩ := high_approximation hR hRM hu ht.2.1
    have hq0 : 0 < q := hR.trans hq
    exact ⟨q,a,hq0,hc,Or.inl ⟨rfl,hq.le,hqm,scaled_radius hM hq0 hb⟩⟩
  · intro j i _
    apply density (lowRegion M R u j) (lowRegion_measurable _ _ _ _) i (level R j)
      (positive_level hR _)
    intro t ht
    have hs := ht.2.1
    obtain ⟨q,a,hq,hsq,ha,hc,hb⟩ := mem_low.mp (shell_subset _ _ _ hs)
    exact ⟨q,a,hq,hc,Or.inr ⟨min_le_left _ _,hsq,scaled_radius hM hq hb,
      shell_effective hM hq ha hc hs⟩⟩

theorem frozen_base_window_energy : ∃ C : ℝ, 0 < C ∧ ∀ n H lo hi : ℕ,
    2^64 ≤ n → 0 < n → Even n → n ≤ H^2 → H ≤ (n - 1).sqrt + 1 →
    lo ≤ hi → hi ≤ H → B13ShortFreeze.label (n + 2 * lo) = B13ShortFreeze.label (n + 2 * hi) →
    (∑ j ∈ Icc lo hi, ‖frozenCoefficient (n + 2 * H) (n + 2 * lo) (n + 2 * j)‖^2) ≤
      C * ((H : ℝ) + 1) * (n : ℝ) ^ (1011 / 512 : ℝ) := by
  obtain ⟨D,hD,left⟩ := left_regions_mass
  obtain ⟨E,hE,globalMass⟩ := frozenSpectrum_energy_eta
  obtain ⟨K,hK,right⟩ := B13SpectrumBounds.right_on_low_deep
  obtain ⟨P,hP,factor⟩ := projection_factor_payable
  obtain ⟨Q,hQ,counter⟩ := shell_count_sq_payable
  let Ch := (2*D)*E*P
  let Cl := (K*Real.sqrt (4*E))*(K*Real.sqrt D)*P
  have hCh : 0 < Ch := by unfold Ch; positivity
  have hCl : 0 ≤ Cl := by unfold Cl; positivity
  refine ⟨2*(Ch+Q*Cl), by positivity,?_⟩
  intro n H lo hi hlarge hn _even hsqrt hH hlo hhi hlabel
  let N := n + 2*H
  let p := n + 2*lo
  let u := n + 2*hi
  let M := 4*H
  let R := localOverlapRadius n
  let S := (Icc lo hi).image (fun j => 2*j)
  let A := frozenSpectrum N false p
  let B := frozenSpectrum N true p
  let F (t : ℝ) := A t * B t
  have hH0 : 0 < H := by
    by_contra! h
    have h₀ : H=0 := by omega
    simp [h₀] at hsqrt
    omega
  have hHn : H ≤ n := by
    have h := Nat.sqrt_le_self (n-1)
    omega
  have hMr : (M : ℝ) = 4 * (H : ℝ) := by simp [M]
  have hM : 0 < M := by unfold M; positivity
  have hN0 : 0 < N := by unfold N; positivity
  have hN : N ≤ 3*n := by unfold N; omega
  have hN5 : N ≤ 5*n := hN.trans (by omega)
  have hnp : n ≤ p := by unfold p; omega
  have hpN : p ≤ N := by unfold p N; omega
  have hnu : n ≤ u := by unfold u; omega
  have huN : u ≤ 5*n := by unfold u; omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have root := half_width_ge_sqrt hsqrt
  have grid : 4*Real.sqrt (n:ℝ) ≤ M := by rw [hMr]; gcongr
  obtain ⟨hR, hRn, hRpow, hpowR⟩ := rationalCutoff_facts hn
  have hRgamma : (n:ℝ)^gamma / 2 ≤ (R:ℝ) := by unfold gamma; linarith
  obtain ⟨k,hk1,hk2⟩ := choose_power_padding hH0
  have hS : S ⊆ range (2^k) := even_sample_offsets_subset ((by omega : 2*hi+1≤2*H+1).trans hk1)
  obtain ⟨threshold,hthreshold,active⟩ := deep_label_threshold hn hlabel
  let high j := movingCoefficient ((highRegion M R u).indicator F) threshold n j
  let lows i j := movingCoefficient ((lowRegion M R u i).indicator F) threshold n j
  have hAcont : Continuous A := frozenSpectrum_continuous _ _ _
  have hBcont : Continuous B := frozenSpectrum_continuous _ _ _
  obtain ⟨hLeftHigh,hLeftLow⟩ := left n p N M u hlarge hnp hpN hN grid
  have hAMass : (∫ t, ‖A t‖^2 ∂unitMeasure) ≤ E*(n:ℝ)^(1+eta) := by
    simpa only [A, mass, Set.indicator_univ, eta] using globalMass n N hn hN0 hN5 false p
  have hBMass : (∫ t, ‖B t‖^2 ∂unitMeasure) ≤ E*(n:ℝ)^(1+eta) := by
    simpa only [B, mass, Set.indicator_univ, eta] using globalMass n N hn hN0 hN5 true p
  let cost := 4 * ((k : ℝ)+1)^2 * (6*(M : ℝ)+12*(1+2*Real.pi*(2^k : ℕ)))
  have hCost : cost ≤ P*(H:ℝ)*(n:ℝ)^eta := by
    simpa only [cost,hMr] using factor n H k hH0 hHn (hk2.trans (by omega))
  have hCostM : cost ≤ P*(M:ℝ)*(n:ℝ)^eta := hCost.trans (by rw [hMr]; gcongr; linarith)
  have hhigh : (∑ j ∈ S, ‖high j‖^2) ≤ Ch * (H:ℝ) * (n:ℝ)^(2-gamma+3*eta) :=
    B13HighProjection.high_moving_energy_of_radius hM n k (highRegion_measurable _ _ _)
      A B hAcont hBcont threshold hthreshold S hS hnr hD.le hE.le hRgamma hLeftHigh hBMass hCost
  have grid' : 4*(n:ℝ)^(1/2:ℝ) ≤ M := by rwa [← Real.sqrt_eq_rpow]
  have hlow (i : ℕ) (_ : i ∈ shellIndices R) :
      (∑ j ∈ S, ‖lows i j‖^2) ≤ Cl * (n:ℝ)^(2*beta+1+4*eta+gamma/2) := by
    have hsub : lowRegion M R u i ⊆ Set.Ioc 0 1 := fun _ ht => ht.2.2
    have hri : (0 : ℝ) < level R i := by exact_mod_cast positive_level hR i
    have hcap : (level R i : ℝ) ≤ 1*(n:ℝ)^gamma := by
      rw [one_mul, gamma]
      exact (by exact_mod_cast min_le_left R (2^i) : (level R i:ℝ)≤R).trans hRpow
    have hpoint t (ht : t ∈ lowRegion M R u i) :
        ‖B t‖ ≤ K*(n:ℝ)^(beta+eta) := by
      have hel : t ∈ low M R :=
        low_mono (min_le_left R (2^i)) (shell_subset _ _ _ ht.1)
      simpa only [B, beta, eta] using right n p u N M R hn hnp hpN hN hnu huN grid' hRpow t
        ⟨hel,ht.2.1⟩
    have h := B13LowProjection.low_sector_projection n M n k hn hM A B hAcont hBcont
      (lowRegion M R u i) (lowRegion_measurable _ _ _ _) hsub threshold hthreshold S hS
      (level R i : ℝ) 1 E D K P hri (by norm_num) hE.le hD.le hK.le hP.le
      hcap (region_volume hM) hAMass (hLeftLow i) hpoint hCostM
    simpa only [lows, F, Cl, Real.sqrt_one, mul_one] using h
  have hcard : ((shellIndices R).card : ℝ)^2 ≤ Q*(n:ℝ)^eta := by
    apply counter n R _ hn hR (hRn.trans (by omega))
    simp [shellIndices]
  have bound := final_energy_budget S (shellIndices R) high lows hn1 root hCh.le hCl hQ.le
    hcard hhigh hlow
  have hEq : (∑ j ∈ Icc lo hi, ‖frozenCoefficient N p (n+2*j)‖^2) =
      ∑ j ∈ S, ‖high j + ∑ i ∈ shellIndices R, lows i j‖^2 := by
    unfold S
    rw [sum_even_sample_offsets]
    apply sum_congr rfl
    intro j hj
    rw [frozen_coefficient_partition M R j hj threshold hthreshold active]
  change (∑ j ∈ Icc lo hi, ‖frozenCoefficient N p (n+2*j)‖^2) ≤ _
  rw [hEq]
  apply bound.trans
  have hExp : (2 : ℝ) - delta = 1011/512 := by norm_num [delta]
  rw [hExp]
  gcongr
  linarith

theorem actual_window_claim :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n H : ℕ, T ≤ n → Even n → n ≤ H^2 → H ≤ n →
      (∑ j ∈ range (H+1),
        (‖actualCoefficient (n+2*j)‖ / ((n+2*j : ℕ) : ℝ))^2) / ((H+1 : ℕ) : ℝ) ≤
          C * (n : ℝ)^(-(13/512 : ℝ)) := by
  obtain ⟨K,hK,frozen⟩ := frozen_base_window_energy
  obtain ⟨C,hC,en⟩ := actual_window_energy_of_frozen (T := 2^64) hK.le frozen
  let weight (n : ℕ) := (‖actualCoefficient n‖ / (n:ℝ))^2
  apply (B13ArithmeticShortWindowCover.window_estimate_iff weight
    (fun _ => sq_nonneg _) (13/512:ℝ) (by norm_num)).mpr
  refine ⟨C,hC,2^64,?_⟩
  intro n hn he
  have h0 : 0 < n := (by decide : 0 < (2^64:ℕ)).trans_le hn
  let S := B13ArithmeticShortWindowCover.sqrtSamples n
  let H := S-1
  have hH : H = (n-1).sqrt+1 := by unfold H S B13ArithmeticShortWindowCover.sqrtSamples; omega
  have hSH : H+1 = S := by unfold H S B13ArithmeticShortWindowCover.sqrtSamples; omega
  obtain ⟨hs,_⟩ := B13ArithmeticShortWindowCover.sqrtSamples_half_width n h0
  have he' := en n H hn h0 he hs hH.le
  have out := actual_window_mean_of_energy h0 he'
  simpa only [weight, hSH] using out

end

end B13ExactProof

end

open Finset MeasureTheory GoldbachTransitionSquare

private noncomputable def mixedB13FrozenCoefficient (n : ℕ) : ℂ :=
    have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; x7 n

private theorem mixedB13FrozenCoefficient_eq (n : ℕ) :
    mixedB13FrozenCoefficient n = B13ShortFreeze.actualCoefficient n := by
  rw [B13ShortFreeze.actualCoefficient_eq_pair]
  unfold mixedB13FrozenCoefficient pairIntegral fourierSum band lowMoebiusWeight phase
    deep wide cutoffU cutoffL cutoffB B13ShortFreeze.topCutoff
  rfl

theorem Conjectures.Goldbach.MixedB13ShortEvenMean :
    have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (‖x7 x8‖ / (↑x8 : ℝ)) ^ (2 : ℕ); have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => (∑ x11 ∈ Finset.range (x10 + (1 : ℕ)), x8 (x9 + (2 : ℕ) * x11)) / (↑(x10 + (1 : ℕ)) : ℝ); ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n H : ℕ, T ≤ n → Even n → n ≤ H^2 → H ≤ n → x9 n H ≤ C*(n : ℝ)^(-(13/512 : ℝ)) := by
  dsimp only
  obtain ⟨C,hC,T,h⟩ := B13ExactProof.actual_window_claim
  refine ⟨C,hC,T,?_⟩
  intro n H hn he hs hH
  change (∑ j ∈ range (H+1), (‖mixedB13FrozenCoefficient (n+2*j)‖ /
    ((n+2*j:ℕ):ℝ))^(2:ℕ)) / ((H+1:ℕ):ℝ) ≤ _
  simp only [mixedB13FrozenCoefficient_eq]
  exact h n H hn he hs hH
