import Mathlib
import Conjectures.Goldbach.BinaryShiftThirteen

/-!
# Goldbach exceptions in moving-alphabet digital boxes

Formalization of an intrinsic power saving for even Goldbach exceptions in
position-dependent base-`b` digit boxes, following Cumberbatch (arXiv:2402.07921),
Brüdern-Kawada-Wooley (2001), and Deuring-Heilbronn / Gallagher (1970),
building on verified analytic infrastructure from `Conjectures.Goldbach.BinaryShiftThirteen`.
-/

namespace DigitalMovingAlphabets

section DigitalCombinatorics

open Finset Real Complex MeasureTheory
open scoped BigOperators Classical Interval

noncomputable def ePhase (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

lemma ePhase_eq_Vv (x : ℝ) : ePhase x = OAI.Ostmann.Vv x := by
  unfold ePhase OAI.Ostmann.Vv
  rfl

lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ePhase_neg (x : ℝ) : ePhase (-x) = star (ePhase x) := by
  rw [ePhase_eq_Vv, ePhase_eq_Vv]
  exact (OAI.Ostmann.V21x x).symm

lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  unfold ePhase
  exact Complex.norm_exp_ofReal_mul_I _

lemma ePhase_int (z : ℤ) : ePhase (z : ℝ) = 1 := by
  rw [ePhase_eq_Vv]
  exact CX.phase_int z

lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase
  fun_prop

lemma ePhase_periodic : Function.Periodic ePhase 1 := by
  intro x
  rw [ePhase_add, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, ePhase_int, mul_one]

/-- Digit box of `k`-digit base-`b` integers with position-dependent alphabets `D i`. -/
def digitBox (b k : ℕ) (D : ℕ → Finset ℕ) : Finset ℕ :=
  (Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D i)

/-- Position-dependent alphabet hypothesis for base `b` and length `k`. -/
def GoodAlphabet (b k : ℕ) (D : ℕ → Finset ℕ) : Prop :=
  ∀ i < k, D i ⊆ Finset.range b ∧ 2 ≤ (D i).card

lemma digitBox_zero (b : ℕ) (D : ℕ → Finset ℕ) : digitBox b 0 D = {0} := by
  ext n
  simp [digitBox]

lemma digitBox_succ_bij {b k : ℕ} {D : ℕ → Finset ℕ} (hb : 2 ≤ b)
    (hD : GoodAlphabet b (k + 1) D) :
    digitBox b (k + 1) D =
      (digitBox b k D ×ˢ D k).image (fun p : ℕ × ℕ => p.1 + p.2 * b ^ k) := by
  have hb0 : 0 < b := by omega
  have hbk0 : 0 < b ^ k := pow_pos hb0 k
  ext m
  simp only [digitBox, mem_filter, mem_range, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨hm, hdig⟩
    refine ⟨m % b ^ k, m / b ^ k, ⟨⟨Nat.mod_lt m hbk0, ?_⟩, ?_⟩, ?_⟩
    · intro i hi
      have hdiv : (m % b ^ k) / b ^ i % b = (m / b ^ i) % b := by
        have hpow : b ^ k = b ^ i * b ^ (k - i) := by
          rw [← pow_add, Nat.add_sub_of_le hi.le]
        have hbi0 : 0 < b ^ i := pow_pos hb0 i
        have hbki : b ∣ b ^ (k - i) := dvd_pow_self b (by omega)
        obtain ⟨c, hc⟩ := hbki
        have hmod : m = m % b ^ k + b ^ i * ((m / b ^ k) * b ^ (k - i)) := by
          calc
            m = m % b ^ k + (m / b ^ k) * b ^ k := by
              simpa [Nat.mul_comm] using (Nat.mod_add_div m (b ^ k)).symm
            _ = m % b ^ k + b ^ i * ((m / b ^ k) * b ^ (k - i)) := by
              rw [hpow]
              ring
        have hq : m / b ^ i = (m % b ^ k) / b ^ i + (m / b ^ k) * b ^ (k - i) := by
          conv_lhs => rw [hmod]
          rw [Nat.add_mul_div_left _ _ hbi0]
        have hq' : m / b ^ i = (m % b ^ k) / b ^ i + b * ((m / b ^ k) * c) := by
          rw [hq, hc]
          ring
        rw [hq', Nat.add_mul_mod_self_left]
      rw [hdiv]
      exact hdig i (Nat.lt_succ_of_lt hi)
    · have hqlt : m / b ^ k < b := by
        rw [Nat.div_lt_iff_lt_mul hbk0]
        simpa [pow_succ, mul_comm] using hm
      have hmod : (m / b ^ k) % b = m / b ^ k := Nat.mod_eq_of_lt hqlt
      rw [← hmod]
      exact hdig k (Nat.lt_succ_self k)
    · simpa [Nat.mul_comm] using Nat.mod_add_div m (b ^ k)
  · rintro ⟨n, d, ⟨⟨hn, hndig⟩, hd⟩, rfl⟩
    have hdb : d < b := mem_range.mp ((hD k (Nat.lt_succ_self k)).1 hd)
    refine ⟨?_, ?_⟩
    · calc
        n + d * b ^ k < b ^ k + d * b ^ k := by omega
        _ = (d + 1) * b ^ k := by ring
        _ ≤ b * b ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = b ^ (k + 1) := by rw [pow_succ, mul_comm]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik_eq
      · have hpow : b ^ k = b ^ i * b ^ (k - i) := by
          rw [← pow_add, Nat.add_sub_of_le hik.le]
        have hbi0 : 0 < b ^ i := pow_pos hb0 i
        obtain ⟨c, hc⟩ := dvd_pow_self b (show k - i ≠ 0 by omega)
        have hq : (n + d * b ^ k) / b ^ i = n / b ^ i + d * b ^ (k - i) := by
          rw [hpow, ← mul_assoc, mul_comm d (b ^ i), mul_assoc, Nat.add_mul_div_left _ _ hbi0]
        have hq' : (n + d * b ^ k) / b ^ i = n / b ^ i + b * (d * c) := by
          rw [hq, hc]
          ring
        rw [hq', Nat.add_mul_mod_self_left]
        exact hndig i hik
      · subst hik_eq
        have hq : (n + d * b ^ i) / b ^ i = d := by
          rw [Nat.add_mul_div_right _ _ hbk0, Nat.div_eq_of_lt hn, zero_add]
        rw [hq, Nat.mod_eq_of_lt hdb]
        exact hd

lemma digitBox_succ_injOn {b k : ℕ} (hb : 2 ≤ b) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2 * b ^ k)
      ((Finset.range (b ^ k) : Set ℕ) ×ˢ Set.univ) := by
  have hbk0 : 0 < b ^ k := pow_pos (by omega) k
  rintro ⟨n₁, d₁⟩ h₁ ⟨n₂, d₂⟩ h₂ heq
  have hn₁ : n₁ < b ^ k := by simpa using h₁.1
  have hn₂ : n₂ < b ^ k := by simpa using h₂.1
  have hmod : n₁ = n₂ := by
    have := congrArg (· % b ^ k) heq
    simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn₁, Nat.mod_eq_of_lt hn₂] using this
  have hdiv : d₁ = d₂ := by
    have := congrArg (· / b ^ k) heq
    simpa [Nat.add_mul_div_right _ _ hbk0, Nat.div_eq_of_lt hn₁, Nat.div_eq_of_lt hn₂] using this
  exact Prod.ext hmod hdiv

lemma card_digitBox {b k : ℕ} {D : ℕ → Finset ℕ} (hb : 2 ≤ b) (hD : GoodAlphabet b k D) :
    (digitBox b k D).card = ∏ i ∈ Finset.range k, (D i).card := by
  induction k with
  | zero => simp [digitBox_zero]
  | succ k ih =>
    have hDk : GoodAlphabet b k D := fun i hi => hD i (Nat.lt_succ_of_lt hi)
    rw [digitBox_succ_bij hb hD, card_image_of_injOn, card_product, ih hDk, prod_range_succ]
    intro p hp q hq heq
    have hp1 : p.1 < b ^ k := mem_range.mp (mem_filter.mp (mem_product.mp hp).1).1
    have hq1 : q.1 < b ^ k := mem_range.mp (mem_filter.mp (mem_product.mp hq).1).1
    exact digitBox_succ_injOn hb ⟨by simpa using hp1, trivial⟩ ⟨by simpa using hq1, trivial⟩ heq

lemma two_pow_le_card_digitBox {b k : ℕ} {D : ℕ → Finset ℕ}
    (hb : 2 ≤ b) (hD : GoodAlphabet b k D) :
    2 ^ k ≤ (digitBox b k D).card := by
  rw [card_digitBox hb hD]
  calc
    2 ^ k = ∏ _i ∈ Finset.range k, 2 := by simp
    _ ≤ ∏ i ∈ Finset.range k, (D i).card :=
      Finset.prod_le_prod (fun i hi => (hD i (mem_range.mp hi)).2)

lemma card_digitBox_le_pow {b k : ℕ} {D : ℕ → Finset ℕ} :
    (digitBox b k D).card ≤ b ^ k := by
  calc
    (digitBox b k D).card ≤ (Finset.range (b ^ k)).card := card_filter_le _ _
    _ = b ^ k := card_range _

lemma digitBox_filter_lt_subset {b k m : ℕ} {D : ℕ → Finset ℕ} (hmk : m ≤ k) :
    (digitBox b k D).filter (fun n => n < b ^ m) ⊆ digitBox b m D := by
  intro n hn
  obtain ⟨hnS, hnm⟩ := mem_filter.mp hn
  obtain ⟨_, hdig⟩ := mem_filter.mp hnS
  exact mem_filter.mpr ⟨mem_range.mpr hnm, fun i hi => hdig i (lt_of_lt_of_le hi hmk)⟩

lemma card_digitBox_mul_two_pow_le {b k m : ℕ} {D : ℕ → Finset ℕ}
    (hb : 2 ≤ b) (hD : GoodAlphabet b k D) (hmk : m ≤ k) :
    (digitBox b m D).card * 2 ^ (k - m) ≤ (digitBox b k D).card := by
  have hDm : GoodAlphabet b m D := fun i hi => hD i (lt_of_lt_of_le hi hmk)
  rw [card_digitBox hb hDm, card_digitBox hb hD]
  have hsplit : (∏ i ∈ Finset.range k, (D i).card) =
      (∏ i ∈ Finset.range m, (D i).card) * ∏ i ∈ Finset.Ico m k, (D i).card := by
    rw [← Finset.prod_union]
    · congr 1
      ext i
      simp only [mem_union, mem_range, mem_Ico]
      omega
    · exact Finset.disjoint_left.mpr (fun i hi₁ hi₂ => by
        have := mem_range.mp hi₁
        have := (mem_Ico.mp hi₂).1
        omega)
  rw [hsplit]
  apply Nat.mul_le_mul_left
  calc
    2 ^ (k - m) = ∏ _i ∈ Finset.Ico m k, 2 := by simp [Nat.card_Ico]
    _ ≤ ∏ i ∈ Finset.Ico m k, (D i).card :=
      Finset.prod_le_prod' (fun i hi => (hD i (mem_Ico.mp hi).2).2)

/-- Multiple counting lemma for moving-alphabet digit boxes. -/
lemma card_digitBox_dvd_pos_le {b m d : ℕ} {D : ℕ → Finset ℕ}
    (hb : 2 ≤ b) (hD : GoodAlphabet b m D) (hd : 1 ≤ d) :
    (((digitBox b m D).filter (fun n => 0 < n ∧ d ∣ n)).card : ℝ) ≤
      2 * ((digitBox b m D).card : ℝ) * (d : ℝ) ^ (-(Real.log 2 / Real.log b)) := by
  have hb0 : 0 < b := by omega
  have hb1 : 1 < b := by omega
  have hbr : (1 : ℝ) < b := by exact_mod_cast hb1
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbr
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hdr : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let m0 := Nat.log b d
  have hm0_le : b ^ m0 ≤ d := Nat.pow_log_le_self b (by omega)
  have hlt_pow : d < b ^ (m0 + 1) := Nat.lt_pow_succ_log_self hb1 d
  by_cases hm : m ≤ m0
  · have hempty : (digitBox b m D).filter (fun n => 0 < n ∧ d ∣ n) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro n hn
      obtain ⟨hnS, hpos, hdvd⟩ := mem_filter.mp hn
      have hnlt : n < b ^ m := mem_range.mp (mem_filter.mp hnS).1
      have hbm : b ^ m ≤ b ^ m0 := Nat.pow_le_pow_right hb0 hm
      have hdn : d ≤ n := Nat.le_of_dvd hpos hdvd
      omega
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  · push_neg at hm
    let D' : ℕ → Finset ℕ := fun j => D (j + m0)
    have hD' : GoodAlphabet b (m - m0) D' := fun j hj => hD (j + m0) (by omega)
    have hcard_le : ((digitBox b m D).filter (fun n => 0 < n ∧ d ∣ n)).card ≤
        (digitBox b (m - m0) D').card := by
      apply Finset.card_le_card_of_injOn (fun n => n / b ^ m0)
      · intro n hn
        obtain ⟨hnS, _, _⟩ := mem_filter.mp hn
        obtain ⟨hnlt, hdig⟩ := mem_filter.mp hnS
        have hbm0 : 0 < b ^ m0 := pow_pos hb0 m0
        refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hbm0, ← pow_add, Nat.sub_add_cancel hm.le]
          exact mem_range.mp hnlt
        · intro j hj
          rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm m0 j]
          exact hdig (j + m0) (by omega)
      · intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨_, _, hd₁⟩ := mem_filter.mp hn₁
        obtain ⟨_, _, hd₂⟩ := mem_filter.mp hn₂
        have hmod₁ : n₁ % b ^ m0 < b ^ m0 := Nat.mod_lt n₁ (pow_pos hb0 m0)
        have hmod₂ : n₂ % b ^ m0 < b ^ m0 := Nat.mod_lt n₂ (pow_pos hb0 m0)
        have h1 := Nat.div_add_mod n₁ (b ^ m0)
        have h2 := Nat.div_add_mod n₂ (b ^ m0)
        dsimp only at heq
        have hge : b ^ m0 * (n₂ / b ^ m0) ≤ n₁ := by
          rw [← heq]
          exact Nat.mul_div_le n₁ (b ^ m0)
        have hge2 : b ^ m0 * (n₂ / b ^ m0) ≤ n₂ := Nat.mul_div_le n₂ (b ^ m0)
        rw [heq] at h1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : d ∣ n₂ - n₁ := Nat.dvd_sub hd₂ hd₁
          have hpos : 0 < n₂ - n₁ := Nat.sub_pos_of_lt hlt
          have hle : d ≤ n₂ - n₁ := Nat.le_of_dvd hpos hsub
          have hlt2 : n₂ - n₁ < b ^ m0 := by
            have : n₂ - n₁ ≤ n₂ % b ^ m0 := by omega
            exact lt_of_le_of_lt this hmod₂
          exact absurd (hm0_le.trans hle) (not_le_of_gt hlt2)
        · have hsub : d ∣ n₁ - n₂ := Nat.dvd_sub hd₁ hd₂
          have hpos : 0 < n₁ - n₂ := Nat.sub_pos_of_lt hgt
          have hle : d ≤ n₁ - n₂ := Nat.le_of_dvd hpos hsub
          have hlt1 : n₁ - n₂ < b ^ m0 := by
            have : n₁ - n₂ ≤ n₁ % b ^ m0 := by omega
            exact lt_of_le_of_lt this hmod₁
          exact absurd (hm0_le.trans hle) (not_le_of_gt hlt1)
    have hprod_split : (digitBox b (m - m0) D').card * 2 ^ m0 ≤ (digitBox b m D).card := by
      rw [card_digitBox hb hD', card_digitBox hb hD]
      have hsplit : (∏ i ∈ Finset.range m, (D i).card) =
          (∏ i ∈ Finset.range m0, (D i).card) * ∏ j ∈ Finset.range (m - m0), (D (j + m0)).card := by
        have h1 : (∏ i ∈ Finset.range m, (D i).card) =
            (∏ i ∈ Finset.range m0, (D i).card) * ∏ i ∈ Finset.Ico m0 m, (D i).card := by
          rw [← Finset.prod_union]
          · congr 1
            ext i
            simp only [mem_union, mem_range, mem_Ico]
            omega
          · exact Finset.disjoint_left.mpr (fun i hi₁ hi₂ => by
              have := mem_range.mp hi₁; have := (mem_Ico.mp hi₂).1; omega)
        rw [h1]
        congr 1
        apply Finset.prod_bij (fun i _ => i - m0)
        · intro i hi; exact mem_range.mpr (by have := mem_Ico.mp hi; omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          have := (mem_Ico.mp hi₁).1; have := (mem_Ico.mp hi₂).1; omega
        · intro j hj
          refine ⟨j + m0, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩
        · intro i hi
          have := (mem_Ico.mp hi).1
          rw [Nat.sub_add_cancel this]
      rw [hsplit, mul_comm]
      apply Nat.mul_le_mul_right
      calc
        2 ^ m0 = ∏ _i ∈ Finset.range m0, 2 := by simp
        _ ≤ ∏ i ∈ Finset.range m0, (D i).card :=
          Finset.prod_le_prod' (fun i hi => (hD i (lt_trans (mem_range.mp hi) hm)).2)
    have hcard_real : (((digitBox b m D).filter (fun n => 0 < n ∧ d ∣ n)).card : ℝ) ≤
        ((digitBox b m D).card : ℝ) / (2 : ℝ) ^ m0 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m0)]
      exact_mod_cast (Nat.mul_le_mul_right (2 ^ m0) hcard_le).trans hprod_split
    have hpow_cmp : (1 : ℝ) / (2 : ℝ) ^ m0 ≤ 2 * (d : ℝ) ^ (-(Real.log 2 / Real.log b)) := by
      have hlog_lt : Real.log (d : ℝ) < ((m0 + 1 : ℕ) : ℝ) * Real.log (b : ℝ) := by
        have h := Real.log_lt_log hdr (by exact_mod_cast hlt_pow : (d : ℝ) < (b : ℝ) ^ (m0 + 1))
        simpa [Real.log_pow] using h
      have hdiv_lt : Real.log (d : ℝ) / Real.log (b : ℝ) < (m0 : ℝ) + 1 := by
        rw [div_lt_iff₀ hlogb]
        simpa [Nat.cast_add, Nat.cast_one] using hlog_lt
      have hexp : -(((m0 : ℝ) + 1) * Real.log 2) ≤ -(Real.log 2 / Real.log b) * Real.log (d : ℝ) := by
        have : (Real.log (d : ℝ) / Real.log (b : ℝ)) * Real.log 2 ≤ ((m0 : ℝ) + 1) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hdiv_lt.le hlog2.le
        linarith [show (Real.log 2 / Real.log b) * Real.log (d : ℝ) =
          (Real.log (d : ℝ) / Real.log b) * Real.log 2 by ring]
      have h2m0 : (1 : ℝ) / (2 : ℝ) ^ m0 = 2 * Real.exp (-(((m0 : ℝ) + 1) * Real.log 2)) := by
        rw [Real.exp_neg, add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num),
          mul_comm (m0 : ℝ), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        field_simp
      rw [h2m0, Real.rpow_def_of_pos hdr, mul_comm (Real.log (d : ℝ))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    calc
      (((digitBox b m D).filter (fun n => 0 < n ∧ d ∣ n)).card : ℝ)
          ≤ ((digitBox b m D).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ m0) := by
            simpa [div_eq_mul_inv] using hcard_real
      _ ≤ ((digitBox b m D).card : ℝ) * (2 * (d : ℝ) ^ (-(Real.log 2 / Real.log b))) :=
            mul_le_mul_of_nonneg_left hpow_cmp (Nat.cast_nonneg _)
      _ = 2 * ((digitBox b m D).card : ℝ) * (d : ℝ) ^ (-(Real.log 2 / Real.log b)) := by ring

/-- Exponential sum of a finite set of natural numbers. -/
noncomputable def setExpSum (A : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ A, ePhase ((n : ℝ) * t)

lemma continuous_setExpSum (A : Finset ℕ) : Continuous (setExpSum A) := by
  unfold setExpSum ePhase
  fun_prop

lemma setExpSum_digitBox_prod {b k : ℕ} {D : ℕ → Finset ℕ}
    (hb : 2 ≤ b) (hD : GoodAlphabet b k D) (t : ℝ) :
    setExpSum (digitBox b k D) t =
      ∏ i ∈ Finset.range k, ∑ d ∈ D i, ePhase ((d : ℝ) * (b : ℝ) ^ i * t) := by
  induction k with
  | zero => simp [setExpSum, digitBox_zero, ePhase_zero]
  | succ k ih =>
    have hDk : GoodAlphabet b k D := fun i hi => hD i (Nat.lt_succ_of_lt hi)
    unfold setExpSum
    rw [digitBox_succ_bij hb hD, sum_image]
    · rw [sum_product, prod_range_succ, ← ih hDk]
      unfold setExpSum
      rw [sum_mul]
      apply sum_congr rfl
      intro n _
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      rw [← ePhase_add]
      congr 1
      push_cast
      ring
    · intro p hp q hq heq
      have hp1 : p.1 < b ^ k := mem_range.mp (mem_filter.mp (mem_product.mp hp).1).1
      have hq1 : q.1 < b ^ k := mem_range.mp (mem_filter.mp (mem_product.mp hq).1).1
      exact digitBox_succ_injOn hb ⟨by simpa using hp1, trivial⟩ ⟨by simpa using hq1, trivial⟩ heq

/-- Distance from a real number to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - round x|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

lemma distToInt_add_int (x : ℝ) (k : ℤ) : distToInt (x + k) = distToInt x := by
  unfold distToInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma distToInt_sub_int (x : ℝ) (k : ℤ) : distToInt (x - k) = distToInt x := by
  simpa [sub_eq_add_neg] using distToInt_add_int x (-k)

lemma norm_one_add_ePhase_le (u : ℝ) :
    ‖(1 : ℂ) + ePhase u‖ ≤ 2 - 4 * (distToInt u) ^ 2 := by
  have hsq : ‖(1 : ℂ) + ePhase u‖ ^ 2 = 4 * (Real.cos (Real.pi * u)) ^ 2 := by
    unfold ePhase
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    have hc : Real.cos (2 * Real.pi * u) = 2 * (Real.cos (Real.pi * u)) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * u)
      simpa [mul_assoc] using this
    have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    nlinarith [hc, hs]
  let v : ℝ := u - round u
  have hv_abs : |v| = distToInt u := rfl
  have hv_half : |v| ≤ 1 / 2 := distToInt_le_half u
  have hsin_eq : |Real.sin (Real.pi * u)| = |Real.sin (Real.pi * v)| := by
    have hu : Real.pi * u = Real.pi * v + (round u : ℤ) * Real.pi := by
      dsimp [v]; ring
    rw [hu, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hsin_ge : 2 * distToInt u ≤ |Real.sin (Real.pi * u)| := by
    rw [hsin_eq, ← hv_abs]
    have harg0 : 0 ≤ Real.pi * |v| := mul_nonneg Real.pi_pos.le (abs_nonneg v)
    have harg1 : Real.pi * |v| ≤ Real.pi / 2 := by
      nlinarith [Real.pi_pos, hv_half]
    have hmul := Real.mul_le_sin harg0 harg1
    have hsin_abs : |Real.sin (Real.pi * v)| = Real.sin (Real.pi * |v|) := by
      rcases le_total 0 v with hv | hv
      · rw [abs_of_nonneg hv, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le hv) (by nlinarith [Real.pi_pos, hv_half, abs_of_nonneg hv]))]
      · rw [abs_of_nonpos hv, ← abs_neg (Real.sin (Real.pi * v)), ← Real.sin_neg, ← mul_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr hv))
            (by nlinarith [Real.pi_pos, hv_half, abs_of_nonpos hv]))]
    rw [hsin_abs]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      2 * |v| = (2 / Real.pi) * (Real.pi * |v|) := by field_simp [hpi]
      _ ≤ Real.sin (Real.pi * |v|) := hmul
  have hcos_sq : 4 * (Real.cos (Real.pi * u)) ^ 2 ≤ (2 - 4 * (distToInt u) ^ 2) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * u)
    have hsin_sq : 4 * (distToInt u) ^ 2 ≤ (Real.sin (Real.pi * u)) ^ 2 := by
      have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (distToInt_nonneg u)) hsin_ge 2
      rw [sq_abs] at h
      nlinarith
    have hdist2 : 0 ≤ (distToInt u) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (4 * (distToInt u) ^ 2)]
  have hrhs : 0 ≤ 2 - 4 * (distToInt u) ^ 2 := by
    have h := pow_le_pow_left₀ (distToInt_nonneg u) (distToInt_le_half u) 2
    nlinarith
  nlinarith [sq_nonneg (‖(1 : ℂ) + ePhase u‖ - (2 - 4 * (distToInt u) ^ 2)), hsq, hcos_sq,
    norm_nonneg ((1 : ℂ) + ePhase u)]

/-- Single-digit character bound using two distinct digits `a < c` in `A`. -/
lemma norm_digitFactor_le {b : ℕ} {A : Finset ℕ} (hb : 2 ≤ b)
    (hAsub : A ⊆ Finset.range b) (hAcard : 2 ≤ A.card)
    {a c : ℕ} (ha : a ∈ A) (hc : c ∈ A) (hac : a < c) (θ : ℝ) :
    ‖∑ d ∈ A, ePhase ((d : ℝ) * θ)‖ ≤
      (A.card : ℝ) * (1 - (4 / (b : ℝ)) * (distToInt (((c - a : ℕ) : ℝ) * θ)) ^ 2) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hAc0 : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hAcb : (A.card : ℝ) ≤ b := by
    exact_mod_cast (card_le_card hAsub).trans_eq (card_range b)
  let B := (A.erase a).erase c
  have hc_er : c ∈ A.erase a := mem_erase.mpr ⟨by omega, hc⟩
  have hsum : (∑ d ∈ A, ePhase ((d : ℝ) * θ)) =
      (ePhase ((a : ℝ) * θ) + ePhase ((c : ℝ) * θ)) + ∑ d ∈ B, ePhase ((d : ℝ) * θ) := by
    rw [← add_sum_erase A _ ha, ← add_sum_erase (A.erase a) _ hc_er]
    ring
  have hpair : ‖ePhase ((a : ℝ) * θ) + ePhase ((c : ℝ) * θ)‖ ≤
      2 - 4 * (distToInt (((c - a : ℕ) : ℝ) * θ)) ^ 2 := by
    have heq : ePhase ((a : ℝ) * θ) + ePhase ((c : ℝ) * θ) =
        ePhase ((a : ℝ) * θ) * (1 + ePhase (((c - a : ℕ) : ℝ) * θ)) := by
      rw [mul_add, mul_one, ← ePhase_add]
      congr 2
      rw [Nat.cast_sub hac.le]
      ring
    rw [heq, norm_mul, norm_ePhase, one_mul]
    exact norm_one_add_ePhase_le _
  have hBsum : ‖∑ d ∈ B, ePhase ((d : ℝ) * θ)‖ ≤ (B.card : ℝ) := by
    calc
      ‖∑ d ∈ B, ePhase ((d : ℝ) * θ)‖ ≤ ∑ d ∈ B, ‖ePhase ((d : ℝ) * θ)‖ := norm_sum_le _ _
      _ = (B.card : ℝ) := by simp [norm_ePhase]
  have hBcard : (B.card : ℝ) + 2 = (A.card : ℝ) := by
    have h1 : B.card + 1 = (A.erase a).card := card_erase_add_one hc_er
    have h2 : (A.erase a).card + 1 = A.card := card_erase_add_one ha
    exact_mod_cast (show B.card + 2 = A.card by omega)
  have hraw : ‖∑ d ∈ A, ePhase ((d : ℝ) * θ)‖ ≤
      (A.card : ℝ) - 4 * (distToInt (((c - a : ℕ) : ℝ) * θ)) ^ 2 := by
    rw [hsum]
    calc
      ‖(ePhase ((a : ℝ) * θ) + ePhase ((c : ℝ) * θ)) + ∑ d ∈ B, ePhase ((d : ℝ) * θ)‖
          ≤ ‖ePhase ((a : ℝ) * θ) + ePhase ((c : ℝ) * θ)‖ + ‖∑ d ∈ B, ePhase ((d : ℝ) * θ)‖ :=
            norm_add_le _ _
      _ ≤ (2 - 4 * (distToInt (((c - a : ℕ) : ℝ) * θ)) ^ 2) + (B.card : ℝ) :=
            (add_le_add) hpair hBsum
      _ = (A.card : ℝ) - 4 * (distToInt (((c - a : ℕ) : ℝ) * θ)) ^ 2 := by linarith
  have hrat : (A.card : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb0).mpr hAcb
  have hsq0 : 0 ≤ 4 * (distToInt (((c - a : ℕ) : ℝ) * θ)) ^ 2 := by positivity
  calc
    ‖∑ d ∈ A, ePhase ((d : ℝ) * θ)‖
        ≤ (A.card : ℝ) - 4 * (distToInt (((c - a : ℕ) : ℝ) * θ)) ^ 2 := hraw
    _ ≤ (A.card : ℝ) - ((A.card : ℝ) / (b : ℝ)) * (4 * (distToInt (((c - a : ℕ) : ℝ) * θ)) ^ 2) := by
          nlinarith
    _ = (A.card : ℝ) * (1 - (4 / (b : ℝ)) * (distToInt (((c - a : ℕ) : ℝ) * θ)) ^ 2) := by ring

/-- Explicit gap `Δ_i ∈ [1, b - 1]` between the two smallest digits of `D i`. -/
def digitGap (D : ℕ → Finset ℕ) (i : ℕ) : ℕ :=
  if h : 2 ≤ (D i).card then
    let hne : (D i).Nonempty := Finset.card_pos.mp (by omega)
    let a := (D i).min' hne
    let c := ((D i).erase a).min' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ((D i).min'_mem hne)]
      omega))
    c - a
  else 1

lemma digitGap_spec {b k : ℕ} {D : ℕ → Finset ℕ} (hD : GoodAlphabet b k D) {i : ℕ} (hi : i < k) :
    ∃ a c : ℕ, a ∈ D i ∧ c ∈ D i ∧ a < c ∧ c - a = digitGap D i ∧
      1 ≤ digitGap D i ∧ digitGap D i < b := by
  have hcard : 2 ≤ (D i).card := (hD i hi).2
  have hne : (D i).Nonempty := Finset.card_pos.mp (by omega)
  let a := (D i).min' hne
  have ha : a ∈ D i := (D i).min'_mem hne
  have hne2 : ((D i).erase a).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ha]; omega)
  let c := ((D i).erase a).min' hne2
  have hc_er : c ∈ (D i).erase a := ((D i).erase a).min'_mem hne2
  have hc : c ∈ D i := (mem_erase.mp hc_er).2
  have hne_ac : c ≠ a := (mem_erase.mp hc_er).1
  have hale : a ≤ c := Finset.min'_le (D i) c hc
  have hac : a < c := lt_of_le_of_ne hale hne_ac.symm
  have hcb : c < b := mem_range.mp ((hD i hi).1 hc)
  have hgap : digitGap D i = c - a := by
    unfold digitGap
    rw [dif_pos hcard]
  refine ⟨a, c, ha, hc, hac, hgap.symm, by omega, by omega⟩

lemma norm_digitFactor_good_le {b k : ℕ} {D : ℕ → Finset ℕ}
    (hb : 2 ≤ b) (hD : GoodAlphabet b k D) {i : ℕ} (hi : i < k) {θ : ℝ}
    (hgood : 1 / (4 * (b : ℝ) ^ 3) ≤ distToInt ((digitGap D i : ℝ) * θ)) :
    ‖∑ d ∈ D i, ePhase ((d : ℝ) * θ)‖ ≤
      ((D i).card : ℝ) * (1 - 1 / (4 * (b : ℝ) ^ 7)) := by
  obtain ⟨a, c, ha, hc, hac, hgap, _, _⟩ := digitGap_spec hD hi
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h1 := norm_digitFactor_le hb (hD i hi).1 (hD i hi).2 ha hc hac θ
  rw [hgap] at h1
  have hsq : (1 / (4 * (b : ℝ) ^ 3)) ^ 2 ≤ (distToInt ((digitGap D i : ℝ) * θ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hgood 2
  have hterm : 1 / (4 * (b : ℝ) ^ 7) ≤ (4 / (b : ℝ)) * (distToInt ((digitGap D i : ℝ) * θ)) ^ 2 := by
    calc
      1 / (4 * (b : ℝ) ^ 7) = (4 / (b : ℝ)) * (1 / (4 * (b : ℝ) ^ 3)) ^ 2 := by field_simp
      _ ≤ (4 / (b : ℝ)) * (distToInt ((digitGap D i : ℝ) * θ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
  calc
    ‖∑ d ∈ D i, ePhase ((d : ℝ) * θ)‖
        ≤ ((D i).card : ℝ) * (1 - (4 / (b : ℝ)) * (distToInt ((digitGap D i : ℝ) * θ)) ^ 2) := h1
    _ ≤ ((D i).card : ℝ) * (1 - 1 / (4 * (b : ℝ) ^ 7)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- Forward-run lemma: consecutive bad indices lock `Δ 0 * x` to a fixed integer `q`
within `1 / (4 b^(t + 1))`. -/
lemma forward_run_approx {b t : ℕ} {Δ : ℕ → ℕ} {x : ℝ}
    (hb : 2 ≤ b) (ht : 1 ≤ t) (hΔ : ∀ s < t, 1 ≤ Δ s ∧ Δ s < b)
    (hbad : ∀ s < t, distToInt ((Δ s : ℝ) * (b : ℝ) ^ s * x) < 1 / (4 * (b : ℝ) ^ 3)) :
    ∃ q : ℤ, |(Δ 0 : ℝ) * x - q| < 1 / (4 * (b : ℝ) ^ (t + 1)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  let q : ℤ := round ((Δ 0 : ℝ) * x)
  suffices h : ∀ s < t, |(Δ 0 : ℝ) * x - q| < 1 / (4 * (b : ℝ) ^ (s + 2)) by
    have ht1 : t - 1 + 2 = t + 1 := by omega
    exact ⟨q, by simpa [ht1] using h (t - 1) (by omega)⟩
  intro s
  induction s with
  | zero =>
    intro h0
    have hbad0 := hbad 0 h0
    simp only [pow_zero, mul_one] at hbad0
    have hpow : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
    calc
      |(Δ 0 : ℝ) * x - q| = distToInt ((Δ 0 : ℝ) * x) := rfl
      _ < 1 / (4 * (b : ℝ) ^ 3) := hbad0
      _ ≤ 1 / (4 * (b : ℝ) ^ 2) := by
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  | succ s ih =>
    intro hs1
    have ihs := ih (Nat.lt_of_succ_lt hs1)
    have hΔ0_pos : (1 : ℝ) ≤ Δ 0 := by exact_mod_cast (hΔ 0 (by omega)).1
    have hΔ0_lt : (Δ 0 : ℝ) < b := by exact_mod_cast (hΔ 0 (by omega)).2
    have hΔs_pos : (1 : ℝ) ≤ Δ (s + 1) := by exact_mod_cast (hΔ (s + 1) hs1).1
    have hΔs_lt : (Δ (s + 1) : ℝ) < b := by exact_mod_cast (hΔ (s + 1) hs1).2
    let p : ℤ := round ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x)
    have hp : |(Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x - p| < 1 / (4 * (b : ℝ) ^ 3) :=
      hbad (s + 1) hs1
    have hmul1 : |(Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x) -
        (Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * q| < 1 / 4 := by
      have hfactor : (Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x) -
          (Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * q =
          ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1)) * ((Δ 0 : ℝ) * x - q) := by ring
      rw [hfactor, abs_mul, abs_of_pos (by positivity)]
      calc
        (Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * |(Δ 0 : ℝ) * x - q|
            < (Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * (1 / (4 * (b : ℝ) ^ (s + 2))) :=
              mul_lt_mul_of_pos_left ihs (by positivity)
        _ < (b : ℝ) * (b : ℝ) ^ (s + 1) * (1 / (4 * (b : ℝ) ^ (s + 2))) := by
              have : (Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) < (b : ℝ) * (b : ℝ) ^ (s + 1) :=
                mul_lt_mul_of_pos_right hΔs_lt (by positivity)
              exact mul_lt_mul_of_pos_right this (by positivity)
        _ = 1 / 4 := by
              have hps : (b : ℝ) ^ (s + 2) = (b : ℝ) * (b : ℝ) ^ (s + 1) := by
                rw [pow_succ', mul_comm]
              rw [hps]
              field_simp
    have hmul2 : |(Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x) -
        (Δ 0 : ℝ) * p| < (Δ 0 : ℝ) / (4 * (b : ℝ) ^ 3) := by
      have hfactor : (Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x) - (Δ 0 : ℝ) * p =
          (Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x - p) := by ring
      rw [hfactor, abs_mul, abs_of_pos (by linarith)]
      have hlt := mul_lt_mul_of_pos_left hp (show (0 : ℝ) < Δ 0 by linarith)
      rwa [mul_one_div] at hlt
    have hmul2' : |(Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x) -
        (Δ 0 : ℝ) * p| < 1 / 4 := by
      apply hmul2.trans
      have : (Δ 0 : ℝ) < (b : ℝ) ^ 3 := by
        calc (Δ 0 : ℝ) < b := hΔ0_lt
          _ ≤ (b : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by omega)
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hint_diff : |(((Δ (s + 1) : ℤ) * (b : ℤ) ^ (s + 1) * q - (Δ 0 : ℤ) * p : ℤ) : ℝ)| < 1 := by
      have htri := abs_sub_le ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * q)
        ((Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x)) ((Δ 0 : ℝ) * p)
      rw [abs_sub_comm ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * q)
        ((Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x))] at htri
      have hlt : |(Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * q - (Δ 0 : ℝ) * p| < 1 := by linarith
      simpa using hlt
    have hint_zero : (Δ (s + 1) : ℤ) * (b : ℤ) ^ (s + 1) * q - (Δ 0 : ℤ) * p = 0 := by
      have h1 : |((Δ (s + 1) : ℤ) * (b : ℤ) ^ (s + 1) * q - (Δ 0 : ℤ) * p)| < 1 := by
        exact_mod_cast hint_diff
      exact Int.abs_lt_one_iff.mp h1
    have hint_eq : ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * q) = (Δ 0 : ℝ) * p := by
      have h := sub_eq_zero.mp hint_zero
      exact_mod_cast h
    have hdiv_step : ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1)) * |(Δ 0 : ℝ) * x - q| <
        (Δ 0 : ℝ) / (4 * (b : ℝ) ^ 3) := by
      have hfactor : ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1)) * |(Δ 0 : ℝ) * x - q| =
          |(Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x) - (Δ 0 : ℝ) * p| := by
        calc
          ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1)) * |(Δ 0 : ℝ) * x - q|
              = |((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1))| * |(Δ 0 : ℝ) * x - q| := by
                rw [abs_of_pos (mul_pos (by linarith) (pow_pos hb0 _))]
          _ = |((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1)) * ((Δ 0 : ℝ) * x - q)| := (abs_mul _ _).symm
          _ = |(Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x) -
                ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * q)| := by congr 1; ring
          _ = |(Δ 0 : ℝ) * ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) * x) - (Δ 0 : ℝ) * p| := by
                rw [hint_eq]
      rw [hfactor]
      exact hmul2
    have hden : (b : ℝ) ^ (s + 1) ≤ (Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1) := by
      nlinarith [pow_pos hb0 (s + 1)]
    have hmain : (b : ℝ) ^ (s + 1) * |(Δ 0 : ℝ) * x - q| < (b : ℝ) / (4 * (b : ℝ) ^ 3) := by
      calc
        (b : ℝ) ^ (s + 1) * |(Δ 0 : ℝ) * x - q|
            ≤ ((Δ (s + 1) : ℝ) * (b : ℝ) ^ (s + 1)) * |(Δ 0 : ℝ) * x - q| :=
              mul_le_mul_of_nonneg_right hden (abs_nonneg _)
        _ < (Δ 0 : ℝ) / (4 * (b : ℝ) ^ 3) := hdiv_step
        _ < (b : ℝ) / (4 * (b : ℝ) ^ 3) := div_lt_div_of_pos_right hΔ0_lt (by positivity)
    calc
      |(Δ 0 : ℝ) * x - q| < ((b : ℝ) / (4 * (b : ℝ) ^ 3)) / (b : ℝ) ^ (s + 1) :=
        (lt_div_iff₀' (pow_pos hb0 (s + 1))).mpr hmain
      _ = 1 / (4 * (b : ℝ) ^ (s + 3)) := by
        rw [show (b : ℝ) ^ (s + 3) = (b : ℝ) ^ 2 * (b : ℝ) ^ (s + 1) by rw [← pow_add]; congr 1; omega]
        field_simp

/-- Grid cells of length `b^(-m)` intersecting the bad set for `J ⊆ range m`. -/
noncomputable def goodCells (b m : ℕ) (Δ : ℕ → ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.range (b ^ m)).filter (fun y =>
    ∃ x ∈ Set.Ico ((y : ℝ) / (b : ℝ) ^ m) (((y + 1 : ℕ) : ℝ) / (b : ℝ) ^ m),
      ∀ i ∈ J, distToInt ((Δ i : ℝ) * (b : ℝ) ^ i * x) < 1 / (4 * (b : ℝ) ^ 3))

/-- Full-run cell count: when all `t` indices `0, ..., t - 1` are bad, at most `2 b` cells survive. -/
lemma card_goodCells_full_run {b t : ℕ} {Δ : ℕ → ℕ}
    (hb : 2 ≤ b) (ht : 1 ≤ t) (hΔ : ∀ s < t, 1 ≤ Δ s ∧ Δ s < b) :
    (goodCells b t Δ (Finset.range t)).card ≤ 2 * b := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbt0 : (0 : ℝ) < (b : ℝ) ^ t := pow_pos hb0 t
  have hΔ0_pos : (0 : ℝ) < Δ 0 := by exact_mod_cast (show 0 < Δ 0 by have := (hΔ 0 (by omega)).1; omega)
  have hΔ0_lt : Δ 0 < b := (hΔ 0 (by omega)).2
  let cand : Finset ℕ := (Finset.range (Δ 0 + 1)).biUnion (fun q =>
    {Int.toNat ⌊(q : ℝ) * (b : ℝ) ^ t / (Δ 0 : ℝ) + 1 / 8⌋,
     Int.toNat (⌊(q : ℝ) * (b : ℝ) ^ t / (Δ 0 : ℝ) + 1 / 8⌋ - 1)})
  have hsub : goodCells b t Δ (Finset.range t) ⊆ cand := by
    intro y hy
    obtain ⟨hy_lt, x, hxI, hbad⟩ := mem_filter.mp hy
    have hx0 : 0 ≤ x := by
      have : (0 : ℝ) ≤ (y : ℝ) / (b : ℝ) ^ t := by positivity
      linarith [hxI.1]
    have hx1 : x < 1 := by
      have hyb : ((y + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ t := by
        exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hy_lt)
      have hdiv : ((y + 1 : ℕ) : ℝ) / (b : ℝ) ^ t ≤ 1 := (div_le_one hbt0).mpr hyb
      linarith [hxI.2]
    obtain ⟨q, hq⟩ := forward_run_approx hb ht hΔ (fun s hs => hbad s (mem_range.mpr hs))
    have hq_err : 1 / (4 * (b : ℝ) ^ (t + 1)) ≤ 1 / (4 * (b : ℝ) ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by norm_num)
    have hq_quarter : |(Δ 0 : ℝ) * x - q| < 1 / 4 := by
      have hb2sq : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
      calc
        |(Δ 0 : ℝ) * x - q| < 1 / (4 * (b : ℝ) ^ (t + 1)) := hq
        _ ≤ 1 / (4 * (b : ℝ) ^ 2) := hq_err
        _ ≤ 1 / 4 := by
          apply one_div_le_one_div_of_le (by norm_num)
          nlinarith
    have hq_nonneg : 0 ≤ q := by
      have h1 : (-1 : ℝ) < (q : ℝ) := by
        have := (abs_lt.mp hq_quarter).2
        have : 0 ≤ (Δ 0 : ℝ) * x := mul_nonneg hΔ0_pos.le hx0
        linarith
      have h2 : (-1 : ℤ) < q := by exact_mod_cast h1
      omega
    have hq_le : q ≤ (Δ 0 : ℤ) := by
      have h1 : (q : ℝ) < (Δ 0 : ℝ) + 1 := by
        have := (abs_lt.mp hq_quarter).1
        have : (Δ 0 : ℝ) * x < (Δ 0 : ℝ) := by nlinarith
        linarith
      have h2 : q < (Δ 0 : ℤ) + 1 := by exact_mod_cast h1
      omega
    let qn : ℕ := q.toNat
    have hqn_eq : (qn : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
    have hqn_mem : qn ∈ Finset.range (Δ 0 + 1) := by
      apply mem_range.mpr
      have : (qn : ℤ) ≤ (Δ 0 : ℤ) := by rw [hqn_eq]; exact hq_le
      omega
    have hscaled : |(b : ℝ) ^ t * x - (qn : ℝ) * (b : ℝ) ^ t / (Δ 0 : ℝ)| < 1 / 8 := by
      have hfac : (b : ℝ) ^ t * x - (qn : ℝ) * (b : ℝ) ^ t / (Δ 0 : ℝ) =
          ((b : ℝ) ^ t / (Δ 0 : ℝ)) * ((Δ 0 : ℝ) * x - (q : ℝ)) := by
        rw [show (qn : ℝ) = (q : ℝ) by exact_mod_cast hqn_eq]
        field_simp [hΔ0_pos.ne']
      rw [hfac, abs_mul, abs_of_pos (div_pos hbt0 hΔ0_pos)]
      have hΔ0_ge1 : (1 : ℝ) ≤ Δ 0 := by exact_mod_cast (hΔ 0 (by omega)).1
      calc
        ((b : ℝ) ^ t / (Δ 0 : ℝ)) * |(Δ 0 : ℝ) * x - q|
            < ((b : ℝ) ^ t / (Δ 0 : ℝ)) * (1 / (4 * (b : ℝ) ^ (t + 1))) :=
              mul_lt_mul_of_pos_left hq (div_pos hbt0 hΔ0_pos)
        _ ≤ (b : ℝ) ^ t * (1 / (4 * (b : ℝ) ^ (t + 1))) := by
              have : (b : ℝ) ^ t / (Δ 0 : ℝ) ≤ (b : ℝ) ^ t := div_le_self hbt0.le hΔ0_ge1
              exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 / (4 * (b : ℝ)) := by rw [pow_succ]; field_simp
        _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hy_lo : (y : ℝ) ≤ (b : ℝ) ^ t * x := by
      have := (div_le_iff₀ hbt0).mp hxI.1
      linarith
    have hy_hi : (b : ℝ) ^ t * x < (y : ℝ) + 1 := by
      have := (lt_div_iff₀ hbt0).mp hxI.2
      push_cast at this
      linarith
    let u : ℝ := (qn : ℝ) * (b : ℝ) ^ t / (Δ 0 : ℝ) + 1 / 8
    have hy_lt_u : (y : ℝ) < u := by
      have := (abs_lt.mp hscaled).2
      dsimp [u]
      linarith
    have hu_lt_y : u - 2 < (y : ℝ) := by
      have := (abs_lt.mp hscaled).1
      dsimp [u]
      linarith
    have hy_le_fl : (y : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr hy_lt_u.le
    have hfl_le : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
    have hfl_lt : (⌊u⌋ - 2 : ℤ) < (y : ℤ) := by
      have : ((⌊u⌋ - 2 : ℤ) : ℝ) < (y : ℝ) := by push_cast; linarith
      exact_mod_cast this
    refine mem_biUnion.mpr ⟨qn, hqn_mem, ?_⟩
    have hcases : (y : ℤ) = ⌊u⌋ ∨ (y : ℤ) = ⌊u⌋ - 1 := by omega
    rcases hcases with h1 | h2
    · have hy_eq : y = Int.toNat ⌊u⌋ := by omega
      rw [hy_eq]
      exact mem_insert_self _ _
    · have hy_eq : y = Int.toNat (⌊u⌋ - 1) := by omega
      rw [hy_eq]
      exact mem_insert_of_mem (mem_singleton.mpr rfl)
  calc
    (goodCells b t Δ (Finset.range t)).card ≤ cand.card := card_le_card hsub
    _ ≤ ∑ _q ∈ Finset.range (Δ 0 + 1), 2 := by
          apply card_biUnion_le.trans
          apply sum_le_sum
          intro q _
          exact card_le_two
    _ = 2 * (Δ 0 + 1) := by simp [mul_comm]
    _ ≤ 2 * b := by omega

/-- Shifting `x` by `b^s` reduces `goodCells` to a smaller length. -/
lemma goodCells_shift_mem {b m s : ℕ} {Δ : ℕ → ℕ} {J J' : Finset ℕ}
    (hb : 2 ≤ b) (hsm : s ≤ m)
    (hJ' : ∀ j ∈ J', j + s ∈ J)
    {y : ℕ} (hy : y ∈ goodCells b m Δ J) :
    y % b ^ (m - s) ∈ goodCells b (m - s) (fun j => Δ (j + s)) J' := by
  have hb0 : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  have hbs0 : 0 < b ^ s := pow_pos hb0 s
  have hbms0 : 0 < b ^ (m - s) := pow_pos hb0 (m - s)
  have hbm_eq : b ^ m = b ^ s * b ^ (m - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsm]
  obtain ⟨hy_lt, x, hxI, hbad⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt y hbms0), ?_⟩
  let q := y / b ^ (m - s)
  let r := y % b ^ (m - s)
  have hy_eq : y = r + q * b ^ (m - s) := by
    simpa [r, q, Nat.mul_comm] using (Nat.mod_add_div y (b ^ (m - s))).symm
  let x' : ℝ := (b : ℝ) ^ s * x - (q : ℝ)
  refine ⟨x', ?_, ?_⟩
  · have hbm_r : (b : ℝ) ^ m = (b : ℝ) ^ s * (b : ℝ) ^ (m - s) := by exact_mod_cast hbm_eq
    have hy_r : (y : ℝ) = (r : ℝ) + (q : ℝ) * (b : ℝ) ^ (m - s) := by exact_mod_cast hy_eq
    constructor
    · rw [div_le_iff₀ (pow_pos hbr (m - s))]
      have h1 := (div_le_iff₀ (pow_pos hbr m)).mp hxI.1
      rw [hbm_r, hy_r] at h1
      dsimp [x']
      nlinarith
    · rw [lt_div_iff₀ (pow_pos hbr (m - s))]
      have h2 := (lt_div_iff₀ (pow_pos hbr m)).mp hxI.2
      rw [hbm_r] at h2
      push_cast at h2 ⊢
      rw [hy_r] at h2
      dsimp [x']
      nlinarith
  · intro j hj
    have hjs : j + s ∈ J := hJ' j hj
    have hbj := hbad (j + s) hjs
    have heq : (Δ (j + s) : ℝ) * (b : ℝ) ^ j * x' =
        (Δ (j + s) : ℝ) * (b : ℝ) ^ (j + s) * x -
          (((Δ (j + s) * b ^ j * q : ℕ) : ℤ) : ℝ) := by
      dsimp [x']
      rw [pow_add]
      push_cast
      ring
    rw [heq, distToInt_sub_int]
    exact hbj

/-- Strong-induction bound on the number of grid cells intersecting the bad set for `J ⊆ range m`. -/
lemma card_goodCells_le (b : ℕ) (hb : 2 ≤ b) :
    ∀ m : ℕ, ∀ (Δ : ℕ → ℕ) (J : Finset ℕ),
      (∀ i < m, 1 ≤ Δ i ∧ Δ i < b) → J ⊆ Finset.range m →
      (goodCells b m Δ J).card ≤ 2 * b * (2 * b ^ 2) ^ (m - J.card) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Δ J hΔ hJsub
    have hb0 : 0 < b := by omega
    by_cases hm0 : m = 0
    · subst hm0
      have : (goodCells b 0 Δ J).card ≤ 1 := by
        calc
          (goodCells b 0 Δ J).card ≤ (Finset.range (b ^ 0)).card := card_filter_le _ _
          _ = 1 := by simp
      have : 1 ≤ 2 * b * (2 * b ^ 2) ^ (0 - J.card) := by simp; omega
      omega
    · by_cases h0J : 0 ∈ J
      · -- Find the first index `t ∈ [1, m]` with `t ∉ J` (or `t = m` if `J = range m`).
        let gaps := (Finset.range m).filter (fun i => i ∉ J)
        by_cases hgaps : gaps.Nonempty
        · let t := gaps.min' hgaps
          have ht_mem : t ∈ gaps := gaps.min'_mem hgaps
          have ht_lt : t < m := mem_range.mp (mem_filter.mp ht_mem).1
          have ht_notJ : t ∉ J := (mem_filter.mp ht_mem).2
          have ht_pos : 1 ≤ t := by
            by_contra h
            have ht0 : t = 0 := by omega
            rw [ht0] at ht_notJ
            exact ht_notJ h0J
          have hinit : ∀ s < t, s ∈ J := by
            intro s hs
            by_contra hsJ
            have hs_mem : s ∈ gaps := mem_filter.mpr ⟨mem_range.mpr (lt_trans hs ht_lt), hsJ⟩
            have := gaps.min'_le s hs_mem
            omega
          let m2 := m - (t + 1)
          let J2 := (Finset.range m2).filter (fun j => j + (t + 1) ∈ J)
          have hJ_split : J.card = t + J2.card := by
            have hdisj : Disjoint (Finset.range t) (J2.image (fun j => j + (t + 1))) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              obtain ⟨j, _, rfl⟩ := mem_image.mp hx2
              have := mem_range.mp hx1
              omega
            have hJeq : J = Finset.range t ∪ J2.image (fun j => j + (t + 1)) := by
              ext i
              simp only [mem_union, mem_range, mem_image, J2, mem_filter]
              constructor
              · intro hi
                have him : i < m := mem_range.mp (hJsub hi)
                by_cases hit : i < t
                · exact Or.inl hit
                · have higt : t + 1 ≤ i := by
                    by_contra h
                    have : i = t := by omega
                    rw [this] at hi
                    exact ht_notJ hi
                  exact Or.inr ⟨i - (t + 1), ⟨by omega, by rwa [Nat.sub_add_cancel higt]⟩,
                    Nat.sub_add_cancel higt⟩
              · rintro (hit | ⟨j, ⟨_, hjJ⟩, rfl⟩)
                · exact hinit i hit
                · exact hjJ
            rw [hJeq, card_union_of_disjoint hdisj, card_range,
              card_image_of_injective _ (fun a c h => by omega)]
          have hJcard_le : J.card ≤ m := (card_le_card hJsub).trans_eq (card_range m)
          have hJ2card_le : J2.card ≤ m2 := by
            calc J2.card ≤ (Finset.range m2).card := card_filter_le _ _
              _ = m2 := card_range m2
          have hdiff : m - J.card = (m2 - J2.card) + 1 := by omega
          have hih := ih m2 (by omega) (fun j => Δ (j + (t + 1))) J2
            (fun j hj => hΔ (j + (t + 1)) (by omega)) (filter_subset _ _)
          -- Map each `y ∈ goodCells b m Δ J` to `(y / b^(m - t), (y / b^m2) % b, y % b^m2)`.
          let W := goodCells b t Δ (Finset.range t)
          let Y2 := goodCells b m2 (fun j => Δ (j + (t + 1))) J2
          have hW_card : W.card ≤ 2 * b :=
            card_goodCells_full_run hb ht_pos (fun s hs => hΔ s (lt_trans hs ht_lt))
          have hcard_prod : (goodCells b m Δ J).card ≤ (W ×ˢ (Finset.range b ×ˢ Y2)).card := by
            apply Finset.card_le_card_of_injOn
              (fun y => (y / b ^ (m - t), (y / b ^ m2) % b, y % b ^ m2))
            · intro y hy
              refine mem_product.mpr ⟨?_, mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hb0), ?_⟩⟩
              · -- First coordinate `y / b^(m - t)` lies in `goodCells b t Δ (range t)`.
                obtain ⟨hy_lt, x, hxI, hbad⟩ := mem_filter.mp hy
                have hbm_eq : b ^ m = b ^ t * b ^ (m - t) := by
                  rw [← pow_add, Nat.add_sub_of_le ht_lt.le]
                have hbmt0 : 0 < b ^ (m - t) := pow_pos hb0 (m - t)
                have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
                refine mem_filter.mpr ⟨mem_range.mpr ?_, x, ?_, ?_⟩
                · rw [Nat.div_lt_iff_lt_mul hbmt0, ← hbm_eq]
                  exact mem_range.mp hy_lt
                · have hdiv_le : (y / b ^ (m - t)) * b ^ (m - t) ≤ y :=
                    Nat.div_mul_le_self y (b ^ (m - t))
                  have hlt_succ : y + 1 ≤ (y / b ^ (m - t) + 1) * b ^ (m - t) := by
                    have h1 := Nat.lt_mul_div_succ y hbmt0
                    rw [Nat.mul_comm] at h1
                    omega
                  have hbm_r : (b : ℝ) ^ m = (b : ℝ) ^ t * (b : ℝ) ^ (m - t) := by
                    exact_mod_cast hbm_eq
                  constructor
                  · apply le_trans _ hxI.1
                    rw [div_le_div_iff₀ (pow_pos hbr t) (pow_pos hbr m), hbm_r]
                    have hr : ((y / b ^ (m - t) : ℕ) : ℝ) * (b : ℝ) ^ (m - t) ≤ (y : ℝ) := by
                      exact_mod_cast hdiv_le
                    nlinarith [pow_pos hbr t]
                  · apply lt_of_lt_of_le hxI.2
                    rw [div_le_div_iff₀ (pow_pos hbr m) (pow_pos hbr t), hbm_r]
                    have hr : ((y + 1 : ℕ) : ℝ) ≤
                        ((y / b ^ (m - t) + 1 : ℕ) : ℝ) * (b : ℝ) ^ (m - t) := by
                      exact_mod_cast hlt_succ
                    nlinarith [pow_pos hbr t]
                · intro s hs
                  exact hbad s (hinit s (mem_range.mp hs))
              · -- Third coordinate `y % b^m2` lies in `Y2`.
                exact goodCells_shift_mem hb (show t + 1 ≤ m by omega)
                  (fun j hj => (mem_filter.mp hj).2) hy
            · intro y₁ _ y₂ _ heq
              simp only [Prod.mk.injEq] at heq
              obtain ⟨hq, hd, hr⟩ := heq
              have hmt : b ^ (m - t) = b * b ^ m2 := by
                rw [show m - t = 1 + m2 by omega, pow_add, pow_one]
              have h1 : y₁ = (y₁ / b ^ m2) * b ^ m2 + y₁ % b ^ m2 := by
                simpa [Nat.mul_comm] using (Nat.div_add_mod y₁ (b ^ m2)).symm
              have h2 : y₂ = (y₂ / b ^ m2) * b ^ m2 + y₂ % b ^ m2 := by
                simpa [Nat.mul_comm] using (Nat.div_add_mod y₂ (b ^ m2)).symm
              have hd1 : y₁ / b ^ m2 = (y₁ / b ^ (m - t)) * b + (y₁ / b ^ m2) % b := by
                have hq1 : (y₁ / b ^ m2) / b = y₁ / b ^ (m - t) := by
                  rw [Nat.div_div_eq_div_mul, mul_comm, ← hmt]
                have := (Nat.div_add_mod (y₁ / b ^ m2) b).symm
                rw [hq1, Nat.mul_comm] at this
                exact this
              have hd2 : y₂ / b ^ m2 = (y₂ / b ^ (m - t)) * b + (y₂ / b ^ m2) % b := by
                have hq2 : (y₂ / b ^ m2) / b = y₂ / b ^ (m - t) := by
                  rw [Nat.div_div_eq_div_mul, mul_comm, ← hmt]
                have := (Nat.div_add_mod (y₂ / b ^ m2) b).symm
                rw [hq2, Nat.mul_comm] at this
                exact this
              rw [h1, h2, hd1, hd2, hq, hd, hr]
          calc
            (goodCells b m Δ J).card ≤ (W ×ˢ (Finset.range b ×ˢ Y2)).card := hcard_prod
            _ = W.card * (b * Y2.card) := by simp [card_product, card_range]
            _ ≤ (2 * b) * (b * (2 * b * (2 * b ^ 2) ^ (m2 - J2.card))) :=
                  Nat.mul_le_mul hW_card (Nat.mul_le_mul_left b hih)
            _ = 2 * b * (2 * b ^ 2) ^ ((m2 - J2.card) + 1) := by rw [pow_succ]; ring
            _ = 2 * b * (2 * b ^ 2) ^ (m - J.card) := by rw [hdiff]
        · -- No gap in `range m`: `J = range m`, so full run of length `m`!
          have hJeq : J = Finset.range m := by
            apply Finset.Subset.antisymm hJsub
            intro i hi
            by_contra hiJ
            exact hgaps ⟨i, mem_filter.mpr ⟨hi, hiJ⟩⟩
          rw [hJeq, card_range, Nat.sub_self, pow_zero, mul_one]
          exact card_goodCells_full_run hb (by omega) hΔ
      · -- `0 ∉ J`: shift by 1.
        let m1 := m - 1
        let J1 := (Finset.range m1).filter (fun j => j + 1 ∈ J)
        have hJ1_card : J1.card = J.card := by
          apply Finset.card_bij (fun j _ => j + 1)
          · intro j hj; exact (mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; omega
          · intro i hi
            have him : i < m := mem_range.mp (hJsub hi)
            have hi0 : i ≠ 0 := fun h => h0J (h ▸ hi)
            refine ⟨i - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel (by omega)]⟩,
              Nat.sub_add_cancel (by omega)⟩
        have hJcard_le : J.card ≤ m1 := by
          rw [← hJ1_card]
          exact (card_filter_le _ _).trans_eq (card_range m1)
        have hdiff : m - J.card = (m1 - J1.card) + 1 := by omega
        have hih := ih m1 (by omega) (fun j => Δ (j + 1)) J1
          (fun j hj => hΔ (j + 1) (by omega)) (filter_subset _ _)
        let Y1 := goodCells b m1 (fun j => Δ (j + 1)) J1
        have hcard_prod : (goodCells b m Δ J).card ≤ (Finset.range b ×ˢ Y1).card := by
          apply Finset.card_le_card_of_injOn (fun y => (y / b ^ m1, y % b ^ m1))
          · intro y hy
            refine mem_product.mpr ⟨mem_range.mpr ?_, ?_⟩
            · have hy_lt : y < b ^ m := mem_range.mp (mem_filter.mp hy).1
              have hbm : b ^ m = b * b ^ m1 := by
                rw [show m = 1 + m1 by omega, pow_add, pow_one]
              rw [Nat.div_lt_iff_lt_mul (pow_pos hb0 m1), ← hbm]
              exact hy_lt
            · exact goodCells_shift_mem hb (by omega) (fun j hj => (mem_filter.mp hj).2) hy
          · intro y₁ _ y₂ _ heq
            simp only [Prod.mk.injEq] at heq
            have h1 := Nat.div_add_mod y₁ (b ^ m1)
            have h2 := Nat.div_add_mod y₂ (b ^ m1)
            rw [← h1, ← h2, heq.1, heq.2]
        have hble : b ≤ 2 * b ^ 2 := by nlinarith
        calc
          (goodCells b m Δ J).card ≤ (Finset.range b ×ˢ Y1).card := hcard_prod
          _ = b * Y1.card := by simp [card_product, card_range]
          _ ≤ b * (2 * b * (2 * b ^ 2) ^ (m1 - J1.card)) := Nat.mul_le_mul_left b hih
          _ = 2 * b * (b * (2 * b ^ 2) ^ (m1 - J1.card)) := by ring
          _ ≤ 2 * b * ((2 * b ^ 2) * (2 * b ^ 2) ^ (m1 - J1.card)) :=
                Nat.mul_le_mul_left (2 * b) (Nat.mul_le_mul_right _ hble)
          _ = 2 * b * (2 * b ^ 2) ^ ((m1 - J1.card) + 1) := by rw [pow_succ']; ring
          _ = 2 * b * (2 * b ^ 2) ^ (m - J.card) := by rw [hdiff]

/-- Moving-alphabet `L^(2r)` moment bound on `digitBox b m D`. -/
lemma integral_setExpSum_digitBox_pow_le {b m r : ℕ} {D : ℕ → Finset ℕ}
    (hb : 2 ≤ b) (hD : GoodAlphabet b m D) :
    (∫ x in (0 : ℝ)..1, ‖setExpSum (digitBox b m D) x‖ ^ (2 * r)) ≤
      2 * (b : ℝ) * ((digitBox b m D).card : ℝ) ^ (2 * r) * ((b : ℝ) ^ m)⁻¹ *
        (1 + 2 * (b : ℝ) ^ 2 * (1 - 1 / (4 * (b : ℝ) ^ 7)) ^ (2 * r)) ^ m := by
  have hb0 : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  have hbm0 : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hbr m
  let Δ := digitGap D
  have hΔ : ∀ i < m, 1 ≤ Δ i ∧ Δ i < b := fun i hi => by
    obtain ⟨_, _, _, _, _, _, h1, h2⟩ := digitGap_spec hD hi
    exact ⟨h1, h2⟩
  let ρ : ℝ := 1 - 1 / (4 * (b : ℝ) ^ 7)
  have hρ0 : 0 ≤ ρ := by
    have : (1 : ℝ) ≤ 4 * (b : ℝ) ^ 7 := by
      have : (1 : ℝ) ≤ (b : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
      linarith
    dsimp [ρ]
    have : 1 / (4 * (b : ℝ) ^ 7) ≤ 1 := div_le_one_of_le₀ this (by positivity)
    linarith
  let F : ℝ → ℝ := fun x => ‖setExpSum (digitBox b m D) x‖ ^ (2 * r)
  have hFcont : Continuous F := ((continuous_setExpSum _).norm).pow (2 * r)
  -- Split `∫_0^1 F` into `b^m` cells `[y / b^m, (y + 1) / b^m]`.
  have hsplit : (∫ x in (0 : ℝ)..1, F x) =
      ∑ y ∈ Finset.range (b ^ m),
        ∫ x in ((y : ℝ) / (b : ℝ) ^ m)..(((y + 1 : ℕ) : ℝ) / (b : ℝ) ^ m), F x := by
    have hsum : ∀ n : ℕ, (∫ x in (0 : ℝ)..((n : ℝ) / (b : ℝ) ^ m), F x) =
        ∑ y ∈ Finset.range n,
          ∫ x in ((y : ℝ) / (b : ℝ) ^ m)..(((y + 1 : ℕ) : ℝ) / (b : ℝ) ^ m), F x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih,
          intervalIntegral.integral_add_adjacent_intervals
            (hFcont.intervalIntegrable _ _) (hFcont.intervalIntegrable _ _)]
    have h1 := hsum (b ^ m)
    simpa [Nat.cast_pow, div_self hbm0.ne'] using h1
  -- Pointwise bound on each cell `y`: compare `F x` against a constant over `J ⊆ range m`.
  let cellBound (y : ℕ) : ℝ :=
    ((digitBox b m D).card : ℝ) ^ (2 * r) *
      ∑ J ∈ (Finset.range m).powerset,
        if y ∈ goodCells b m Δ J then ρ ^ (2 * r * (m - J.card)) else 0
  have hcell : ∀ y ∈ Finset.range (b ^ m),
      (∫ x in ((y : ℝ) / (b : ℝ) ^ m)..(((y + 1 : ℕ) : ℝ) / (b : ℝ) ^ m), F x) ≤
        ((b : ℝ) ^ m)⁻¹ * cellBound y := by
    intro y hy
    let lo : ℝ := (y : ℝ) / (b : ℝ) ^ m
    let hi : ℝ := ((y + 1 : ℕ) : ℝ) / (b : ℝ) ^ m
    have hlohi : lo ≤ hi := by
      dsimp [lo, hi]
      apply div_le_div_of_nonneg_right _ hbm0.le
      exact_mod_cast Nat.le_succ y
    have hconst : (∫ _x in lo..hi, cellBound y) = ((b : ℝ) ^ m)⁻¹ * cellBound y := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : hi - lo = ((b : ℝ) ^ m)⁻¹ := by
        dsimp [lo, hi]
        push_cast
        field_simp [hbm0.ne']
        ring
      rw [hlen]
    rw [← hconst]
    have hpoint : ∀ x ∈ Set.Ico lo hi, F x ≤ cellBound y := by
      intro x hx
      let Jx := (Finset.range m).filter (fun i =>
        distToInt ((Δ i : ℝ) * (b : ℝ) ^ i * x) < 1 / (4 * (b : ℝ) ^ 3))
      have hJx_sub : Jx ∈ (Finset.range m).powerset := mem_powerset.mpr (filter_subset _ _)
      have hy_good : y ∈ goodCells b m Δ Jx :=
        mem_filter.mpr ⟨hy, x, hx, fun i hi => (mem_filter.mp hi).2⟩
      have hnorm_prod : ‖setExpSum (digitBox b m D) x‖ ≤
          ((digitBox b m D).card : ℝ) * ρ ^ (m - Jx.card) := by
        rw [setExpSum_digitBox_prod hb hD x, norm_prod, card_digitBox hb hD, Nat.cast_prod]
        have hfac : ∀ i ∈ Finset.range m,
            ‖∑ d ∈ D i, ePhase ((d : ℝ) * (b : ℝ) ^ i * x)‖ ≤
              ((D i).card : ℝ) * (if i ∈ Jx then 1 else ρ) := by
          intro i hi
          have him : i < m := mem_range.mp hi
          by_cases hiJ : i ∈ Jx
          · rw [if_pos hiJ, mul_one]
            calc
              ‖∑ d ∈ D i, ePhase ((d : ℝ) * (b : ℝ) ^ i * x)‖
                  ≤ ∑ d ∈ D i, ‖ePhase ((d : ℝ) * (b : ℝ) ^ i * x)‖ := norm_sum_le _ _
              _ = ((D i).card : ℝ) := by simp [norm_ePhase]
          · rw [if_neg hiJ]
            have hgood : 1 / (4 * (b : ℝ) ^ 3) ≤
                distToInt ((digitGap D i : ℝ) * ((b : ℝ) ^ i * x)) := by
              have hnot : ¬ distToInt ((Δ i : ℝ) * (b : ℝ) ^ i * x) < 1 / (4 * (b : ℝ) ^ 3) :=
                fun hlt => hiJ (mem_filter.mpr ⟨hi, hlt⟩)
              simpa [Δ, mul_assoc] using le_of_not_gt hnot
            have h1 := norm_digitFactor_good_le hb hD him hgood
            simpa [mul_assoc, ρ] using h1
        calc
          ∏ i ∈ Finset.range m, ‖∑ d ∈ D i, ePhase ((d : ℝ) * (b : ℝ) ^ i * x)‖
              ≤ ∏ i ∈ Finset.range m, (((D i).card : ℝ) * (if i ∈ Jx then 1 else ρ)) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
          _ = (∏ i ∈ Finset.range m, ((D i).card : ℝ)) *
                ∏ i ∈ Finset.range m, (if i ∈ Jx then 1 else ρ) := prod_mul_distrib
          _ = (∏ i ∈ Finset.range m, ((D i).card : ℝ)) * ρ ^ (m - Jx.card) := by
                congr 1
                rw [prod_ite, prod_const_one, one_mul, prod_const]
                congr 1
                have hfilt : (Finset.range m).filter (fun i => i ∉ Jx) = Finset.range m \ Jx := by
                  ext i; simp [mem_sdiff]
                rw [hfilt, card_sdiff_of_subset (filter_subset _ _), card_range]
      have hpow : F x ≤ ((digitBox b m D).card : ℝ) ^ (2 * r) * ρ ^ (2 * r * (m - Jx.card)) := by
        dsimp [F]
        calc
          ‖setExpSum (digitBox b m D) x‖ ^ (2 * r)
              ≤ (((digitBox b m D).card : ℝ) * ρ ^ (m - Jx.card)) ^ (2 * r) :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_prod (2 * r)
          _ = ((digitBox b m D).card : ℝ) ^ (2 * r) * ρ ^ (2 * r * (m - Jx.card)) := by
                rw [mul_pow, ← pow_mul, mul_comm (m - Jx.card) (2 * r)]
      apply hpow.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsingle := Finset.single_le_sum
        (f := fun J => if y ∈ goodCells b m Δ J then ρ ^ (2 * r * (m - J.card)) else 0)
        (fun J _ => by split_ifs <;> positivity) hJx_sub
      simpa [hy_good] using hsingle
    have hpoint_closed : ∀ x ∈ Set.Icc lo hi, F x ≤ cellBound y := by
      intro x hx
      by_cases hxh : x = hi
      · subst hxh
        have hlolt : lo < hi := by
          dsimp [lo, hi]
          apply div_lt_div_of_pos_right _ hbm0
          exact_mod_cast Nat.lt_succ_self y
        have hseq : Filter.Tendsto (fun n : ℕ => hi - (hi - lo) / (n + 2 : ℝ))
            Filter.atTop (nhds hi) := by
          have h0 : Filter.Tendsto (fun n : ℕ => (hi - lo) / ((n : ℝ) + 2))
              Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        apply le_of_tendsto (hFcont.tendsto hi |>.comp hseq)
        filter_upwards with n
        apply hpoint
        have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hfrac_pos : 0 < (hi - lo) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
        have hfrac_le : (hi - lo) / ((n : ℝ) + 2) ≤ hi - lo :=
          div_le_self (by linarith) (by linarith)
        exact ⟨by linarith, by linarith⟩
      · exact hpoint x ⟨hx.1, lt_of_le_of_ne hx.2 hxh⟩
    exact intervalIntegral.integral_mono_on hlohi
      (hFcont.intervalIntegrable lo hi) intervalIntegrable_const hpoint_closed
  -- Sum over cells `y`, swap sums, apply `card_goodCells_le` and binomial theorem.
  have hsum_cells : (∫ x in (0 : ℝ)..1, F x) ≤
      ((digitBox b m D).card : ℝ) ^ (2 * r) * ((b : ℝ) ^ m)⁻¹ *
        ∑ J ∈ (Finset.range m).powerset,
          ((goodCells b m Δ J).card : ℝ) * ρ ^ (2 * r * (m - J.card)) := by
    rw [hsplit]
    calc
      ∑ y ∈ Finset.range (b ^ m),
          ∫ x in ((y : ℝ) / (b : ℝ) ^ m)..(((y + 1 : ℕ) : ℝ) / (b : ℝ) ^ m), F x
          ≤ ∑ y ∈ Finset.range (b ^ m), ((b : ℝ) ^ m)⁻¹ * cellBound y :=
            sum_le_sum hcell
      _ = ((digitBox b m D).card : ℝ) ^ (2 * r) * ((b : ℝ) ^ m)⁻¹ *
            ∑ y ∈ Finset.range (b ^ m), ∑ J ∈ (Finset.range m).powerset,
              if y ∈ goodCells b m Δ J then ρ ^ (2 * r * (m - J.card)) else 0 := by
            simp only [cellBound, mul_sum]
            apply sum_congr rfl
            intro y _
            apply sum_congr rfl
            intro J _
            ring
      _ = ((digitBox b m D).card : ℝ) ^ (2 * r) * ((b : ℝ) ^ m)⁻¹ *
            ∑ J ∈ (Finset.range m).powerset,
              ((goodCells b m Δ J).card : ℝ) * ρ ^ (2 * r * (m - J.card)) := by
            congr 1
            rw [Finset.sum_comm]
            apply sum_congr rfl
            intro J _
            rw [← sum_filter]
            have hfilt : (Finset.range (b ^ m)).filter (fun y => y ∈ goodCells b m Δ J) =
                goodCells b m Δ J := by
              ext y
              simp only [mem_filter, and_iff_right_iff_imp]
              intro hy
              exact (mem_filter.mp hy).1
            rw [hfilt, sum_const, nsmul_eq_mul]
  let c : ℝ := 2 * (b : ℝ) ^ 2 * ρ ^ (2 * r)
  have hbinom : (∑ J ∈ (Finset.range m).powerset, c ^ (m - J.card)) = (1 + c) ^ m := by
    have hcompl : (∑ J ∈ (Finset.range m).powerset, c ^ (m - J.card)) =
        ∑ K ∈ (Finset.range m).powerset, c ^ K.card := by
      apply Finset.sum_bij (fun J _ => Finset.range m \ J)
      · intro J _; exact mem_powerset.mpr sdiff_subset
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have h1 := mem_powerset.mp hJ₁
        have h2 := mem_powerset.mp hJ₂
        ext i
        by_cases him : i ∈ Finset.range m
        · have := congrArg (fun S => i ∈ S) heq
          simp only [mem_sdiff, him, true_and] at this
          tauto
        · exact ⟨fun h => absurd (h1 h) him, fun h => absurd (h2 h) him⟩
      · intro K hK
        have hKsub := mem_powerset.mp hK
        refine ⟨Finset.range m \ K, mem_powerset.mpr sdiff_subset, ?_⟩
        ext i
        simp only [mem_sdiff]
        by_cases hi : i ∈ K
        · simp [hi, hKsub hi]
        · simp [hi]
      · intro J hJ
        rw [card_sdiff_of_subset (mem_powerset.mp hJ), card_range]
    rw [hcompl]
    have hprod := Finset.prod_one_add (s := Finset.range m) (f := fun _ => c)
    simpa only [prod_const, card_range] using hprod.symm
  calc
    (∫ x in (0 : ℝ)..1, F x)
        ≤ ((digitBox b m D).card : ℝ) ^ (2 * r) * ((b : ℝ) ^ m)⁻¹ *
            ∑ J ∈ (Finset.range m).powerset,
              ((goodCells b m Δ J).card : ℝ) * ρ ^ (2 * r * (m - J.card)) := hsum_cells
    _ ≤ ((digitBox b m D).card : ℝ) ^ (2 * r) * ((b : ℝ) ^ m)⁻¹ *
            ∑ J ∈ (Finset.range m).powerset,
              (2 * (b : ℝ) * (2 * (b : ℝ) ^ 2) ^ (m - J.card)) * ρ ^ (2 * r * (m - J.card)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum
          intro J hJ
          have hcJ : ((goodCells b m Δ J).card : ℝ) ≤
              2 * (b : ℝ) * (2 * (b : ℝ) ^ 2) ^ (m - J.card) := by
            exact_mod_cast card_goodCells_le b hb m Δ J hΔ (mem_powerset.mp hJ)
          exact mul_le_mul_of_nonneg_right hcJ (by positivity)
    _ = 2 * (b : ℝ) * ((digitBox b m D).card : ℝ) ^ (2 * r) * ((b : ℝ) ^ m)⁻¹ *
          ∑ J ∈ (Finset.range m).powerset, c ^ (m - J.card) := by
          have hterm : ∀ J ∈ (Finset.range m).powerset,
              (2 * (b : ℝ) * (2 * (b : ℝ) ^ 2) ^ (m - J.card)) * ρ ^ (2 * r * (m - J.card)) =
                2 * (b : ℝ) * c ^ (m - J.card) := by
            intro J _
            dsimp [c]
            rw [mul_pow, ← pow_mul]
            ring
          rw [sum_congr rfl hterm, ← mul_sum]
          ring
    _ = 2 * (b : ℝ) * ((digitBox b m D).card : ℝ) ^ (2 * r) * ((b : ℝ) ^ m)⁻¹ * (1 + c) ^ m := by
          rw [hbinom]

/-- Even `2r`-th moment of `setExpSum A` equals the number of `2r`-tuple additive collisions in `A`. -/
lemma integral_setExpSum_pow_eq_collisions (A : Finset ℕ) (r : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖setExpSum A x‖ ^ (2 * r)) =
      ((((Fintype.piFinset (fun _ : Fin r => A)) ×ˢ (Fintype.piFinset (fun _ : Fin r => A))).filter
        (fun p => (∑ j : Fin r, p.1 j) = ∑ j : Fin r, p.2 j)).card : ℝ) := by
  let P := Fintype.piFinset (fun _ : Fin r => A)
  have hexpand : ∀ x : ℝ, ((‖setExpSum A x‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ p ∈ P ×ˢ P, ePhase ((((∑ j : Fin r, p.1 j : ℕ) : ℤ) - ((∑ j : Fin r, p.2 j : ℕ) : ℤ) : ℝ) * x) := by
    intro x
    have hnorm2 : ((‖setExpSum A x‖ ^ 2 : ℝ) : ℂ) = setExpSum A x * star (setExpSum A x) := by
      change ((‖setExpSum A x‖ ^ 2 : ℝ) : ℂ) = setExpSum A x * (starRingEnd ℂ) (setExpSum A x)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpow : ((‖setExpSum A x‖ ^ (2 * r) : ℝ) : ℂ) =
        (setExpSum A x) ^ r * (star (setExpSum A x)) ^ r := by
      rw [pow_mul, Complex.ofReal_pow, hnorm2, mul_pow]
    rw [hpow]
    have hA_pow : (setExpSum A x) ^ r =
        ∑ u ∈ P, ePhase (((∑ j : Fin r, u j : ℕ) : ℝ) * x) := by
      unfold setExpSum
      rw [Finset.sum_pow']
      apply sum_congr rfl
      intro u _
      have hprod : ∀ (s : Finset (Fin r)),
          (∏ j ∈ s, ePhase ((u j : ℝ) * x)) = ePhase (((∑ j ∈ s, u j : ℕ) : ℝ) * x) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [ePhase_zero]
        | insert a s ha ih =>
          rw [prod_insert ha, sum_insert ha, ih, ← ePhase_add]
          congr 1
          push_cast
          ring
      exact hprod Finset.univ
    have hA_conj : (star (setExpSum A x)) ^ r =
        ∑ v ∈ P, ePhase (-(((∑ j : Fin r, v j : ℕ) : ℝ) * x)) := by
      rw [← star_pow, hA_pow, star_sum]
      apply sum_congr rfl
      intro v _
      exact (ePhase_neg _).symm
    rw [hA_pow, hA_conj, sum_mul_sum, ← sum_product']
    apply sum_congr rfl
    intro p _
    rw [← ePhase_add]
    congr 1
    push_cast
    ring
  have hintC : (∫ x in (0 : ℝ)..1, ((‖setExpSum A x‖ ^ (2 * r) : ℝ) : ℂ)) =
      (((P ×ˢ P).filter (fun p => (∑ j : Fin r, p.1 j) = ∑ j : Fin r, p.2 j)).card : ℂ) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum (s := P ×ˢ P)
      (f := fun p x => ePhase ((((∑ j : Fin r, p.1 j : ℕ) : ℤ) - ((∑ j : Fin r, p.2 j : ℕ) : ℤ) : ℝ) * x))
      (fun p _ => (continuous_ePhase.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    have hmode : ∀ p ∈ P ×ˢ P,
        (∫ x in (0 : ℝ)..1,
          ePhase ((((∑ j : Fin r, p.1 j : ℕ) : ℤ) - ((∑ j : Fin r, p.2 j : ℕ) : ℤ) : ℝ) * x)) =
        if (∑ j : Fin r, p.1 j) = ∑ j : Fin r, p.2 j then (1 : ℂ) else 0 := by
      intro p _
      have h1 := CX.fourier_mode (((∑ j : Fin r, p.1 j : ℕ) : ℤ) - ((∑ j : Fin r, p.2 j : ℕ) : ℤ))
      have hiff : ((((∑ j : Fin r, p.1 j : ℕ) : ℤ) - ((∑ j : Fin r, p.2 j : ℕ) : ℤ)) = 0) ↔
          (∑ j : Fin r, p.1 j) = ∑ j : Fin r, p.2 j := by omega
      simp_rw [ePhase_eq_Vv]
      simpa only [hiff, Int.cast_sub] using h1
    rw [sum_congr rfl hmode, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hre := congrArg Complex.re hintC
  rw [intervalIntegral.integral_ofReal] at hre
  simpa only [Complex.ofReal_re, Complex.natCast_re] using hre

lemma integral_setExpSum_subset_pow_le {A B : Finset ℕ} (hAB : A ⊆ B) (r : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖setExpSum A x‖ ^ (2 * r)) ≤
      ∫ x in (0 : ℝ)..1, ‖setExpSum B x‖ ^ (2 * r) := by
  rw [integral_setExpSum_pow_eq_collisions A r, integral_setExpSum_pow_eq_collisions B r]
  have hpi : Fintype.piFinset (fun _ : Fin r => A) ⊆ Fintype.piFinset (fun _ : Fin r => B) := by
    intro u hu
    exact Fintype.mem_piFinset.mpr (fun j => hAB (Fintype.mem_piFinset.mp hu j))
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.product_subset_product hpi hpi))

end DigitalCombinatorics

/-!
## Section 2: Siegel Lower Bound, Page Zero-Free Region, and Deuring-Heilbronn Repulsion
-/

namespace ZeroRepulsion

open Complex Metric Set Finset Filter Topology Goldbach DirichletCharacter
open GoldbachTwistedMellin (regularizedL_ne_zero_right logHeight_mono_abs)
open scoped BigOperators Classical

/-! ### Part 2A: Effective-form Siegel Lower Bound for Real Zeros -/

set_option maxHeartbeats 2000000 in
lemma siegel_beta_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
      χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, β < 1 → χ.LFunction (β : ℂ) = 0 →
        c * (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 - β := by
  obtain ⟨c₁, hc₁, hsiegel⟩ :=
    OAI.LargePrimeGaps.quadratic_siegel (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨K₁, hK₁, hderiv⟩ :=
    OAI.LargePrimeGaps.LFunction_deriv_norm_small_power (ε := 1 / 8) (by norm_num) (by norm_num)
  let c : ℝ := min (1 / 16) (c₁ / (K₁ * (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ)))
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by norm_num) (by positivity)
  refine ⟨c, hc, ?_⟩
  intro r _ χ hprim hχ hχ2 β hβ1 hzero
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr1
  have hrpow_le1 : (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
  by_cases hβlow : β < 15 / 16
  · calc
      c * (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 / 16 : ℝ) * 1 :=
        mul_le_mul (min_le_left _ _) hrpow_le1 (by positivity) (by norm_num)
      _ ≤ 1 - β := by linarith
  · push Not at hβlow
    have hL1 : c₁ * ((r : ℝ) + 1) ^ (-(1 / 8 : ℝ)) ≤ ‖χ.LFunction 1‖ :=
      hsiegel r χ hprim hχ hχ2
    let M : ℝ := K₁ * (((r : ℝ) + 2) * 3) ^ (1 / 4 : ℝ)
    have hM0 : 0 < M := by dsimp [M]; positivity
    have hdiff : ∀ x ∈ Set.Icc β 1,
        HasDerivWithinAt (fun t : ℝ => χ.LFunction (t : ℂ)) (deriv χ.LFunction (x : ℂ)) (Set.Icc β 1) x := by
      intro x _
      have hd : HasDerivAt χ.LFunction (deriv χ.LFunction (x : ℂ)) (x : ℂ) :=
        (DirichletCharacter.differentiable_LFunction hχ (x : ℂ)).hasDerivAt
      exact hd.comp_ofReal.hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Icc β 1, ‖deriv χ.LFunction (x : ℂ)‖ ≤ M := by
      intro x hx
      have hre : 1 - (1 / 8 : ℝ) / 2 ≤ ((x : ℂ)).re := by
        rw [Complex.ofReal_re]
        linarith [hx.1]
      have hnorm : ‖(x : ℂ)‖ + 2 ≤ 3 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
        linarith [hx.2]
      have hd := hderiv r χ hχ (x : ℂ) hre
      rw [show 2 * (1 / 8 : ℝ) = 1 / 4 by norm_num] at hd
      refine hd.trans ?_
      dsimp [M]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by norm_num)) hK₁.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => χ.LFunction (t : ℂ))
      (f' := fun x : ℝ => deriv χ.LFunction (x : ℂ))
      hdiff hbound (convex_Icc β 1) (Set.left_mem_Icc.mpr hβ1.le) (Set.right_mem_Icc.mpr hβ1.le)
    simp only [Complex.ofReal_one, hzero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hβ1.le)] at hmvt
    have h1 : c₁ * ((r : ℝ) + 2) ^ (-(1 / 8 : ℝ)) ≤ M * (1 - β) := by
      have hr12 : ((r : ℝ) + 2) ^ (-(1 / 8 : ℝ)) ≤ ((r : ℝ) + 1) ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      exact (mul_le_mul_of_nonneg_left hr12 hc₁.le).trans (hL1.trans hmvt)
    have hr2_le : (r : ℝ) + 2 ≤ 3 * (r : ℝ) := by linarith
    have hpow_comb : ((r : ℝ) + 2) ^ (-(3 / 8 : ℝ)) =
        ((r : ℝ) + 2) ^ (-(1 / 8 : ℝ)) / ((r : ℝ) + 2) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_sub (by positivity)]
      congr 1
      norm_num
    have hr_cmp : (3 : ℝ) ^ (-(3 / 8 : ℝ)) * (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((r : ℝ) + 2) ^ (-(3 / 8 : ℝ)) := by
      calc
        (3 : ℝ) ^ (-(3 / 8 : ℝ)) * (r : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ (3 : ℝ) ^ (-(3 / 8 : ℝ)) * (r : ℝ) ^ (-(3 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by positivity)
        _ = (3 * (r : ℝ)) ^ (-(3 / 8 : ℝ)) :=
              (Real.mul_rpow (by norm_num) hr0.le).symm
        _ ≤ ((r : ℝ) + 2) ^ (-(3 / 8 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hr2_le (by norm_num)
    have hM_eq : M = K₁ * (3 : ℝ) ^ (1 / 4 : ℝ) * ((r : ℝ) + 2) ^ (1 / 4 : ℝ) := by
      dsimp [M]
      rw [Real.mul_rpow (by positivity) (by norm_num)]
      ring
    have hdiv : c₁ * ((r : ℝ) + 2) ^ (-(1 / 8 : ℝ)) / M ≤ 1 - β :=
      (div_le_iff₀ hM0).mpr (by linarith)
    have hrew : c₁ * ((r : ℝ) + 2) ^ (-(1 / 8 : ℝ)) / M =
        (c₁ / (K₁ * (3 : ℝ) ^ (1 / 4 : ℝ))) * ((r : ℝ) + 2) ^ (-(3 / 8 : ℝ)) := by
      rw [hM_eq, hpow_comb]
      field_simp
    calc
      c * (r : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (c₁ / (K₁ * (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 8 : ℝ))) *
              (r : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (c₁ / (K₁ * (3 : ℝ) ^ (1 / 4 : ℝ))) *
            ((3 : ℝ) ^ (-(3 / 8 : ℝ)) * (r : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
            have hne1 : K₁ ≠ 0 := hK₁.ne'
            have hne2 : (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
            have hne3 : (3 : ℝ) ^ (3 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
            field_simp [hne1, hne2, hne3]
      _ ≤ (c₁ / (K₁ * (3 : ℝ) ^ (1 / 4 : ℝ))) * ((r : ℝ) + 2) ^ (-(3 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hr_cmp (by positivity)
      _ = c₁ * ((r : ℝ) + 2) ^ (-(1 / 8 : ℝ)) / M := hrew.symm
      _ ≤ 1 - β := hdiv

/-! ### Part 2B: Removable Singularities and Uniform Disk Partial Fraction for `regularizedL` -/

set_option maxHeartbeats 1000000 in
lemma removable_singularity_finset {U : Set ℂ} (hU : IsOpen U) (Z : Finset ℂ)
    (f : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ f (U \ (Z : Set ℂ)))
    (hb : ∀ z ∈ U \ (Z : Set ℂ), ‖f z‖ ≤ M) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g U ∧
      (∀ z ∈ U, z ∉ Z → g z = f z) ∧
      (∀ z ∈ U, ‖g z‖ ≤ M) := by
  induction Z using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨f, by simpa using hd, fun _ _ _ => rfl, fun z hz => hb z (by simpa using hz)⟩
  | @insert a S ha ih =>
    let V : Set ℂ := U \ (S : Set ℂ)
    have hVopen : IsOpen V := hU.sdiff S.finite_toSet.isClosed
    have hVdiff : V \ {a} = U \ ((insert a S : Finset ℂ) : Set ℂ) := by
      ext z
      simp [V, mem_diff, Finset.mem_insert]
      tauto
    by_cases haU : a ∈ U
    · have haV : a ∈ V := ⟨haU, by simpa using ha⟩
      have hnhds : V ∈ 𝓝 a := hVopen.mem_nhds haV
      have hd' : DifferentiableOn ℂ f (V \ {a}) := hVdiff ▸ hd
      have hb' : ∀ z ∈ V \ {a}, ‖f z‖ ≤ M := fun z hz => hb z (hVdiff ▸ hz)
      have hbdd : BddAbove ((norm ∘ f) '' (V \ {a})) :=
        ⟨M, by rintro y ⟨z, hz, rfl⟩; exact hb' z hz⟩
      let f₁ : ℂ → ℂ := Function.update f a (limUnder (𝓝[≠] a) f)
      have hdf₁ : DifferentiableOn ℂ f₁ V :=
        Complex.differentiableOn_update_limUnder_of_bddAbove hnhds hd' hbdd
      have hbf₁ : ∀ z ∈ V, ‖f₁ z‖ ≤ M := by
        intro z hz
        by_cases hza : z = a
        · subst hza
          have hcont : ContinuousAt f₁ z := (hdf₁.differentiableAt hnhds).continuousAt
          have htend : Tendsto (fun w => ‖f₁ w‖) (𝓝[≠] z) (𝓝 ‖f₁ z‖) :=
            (hcont.norm).tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ w in 𝓝[≠] z, ‖f₁ w‖ ≤ M := by
            filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with w hw hne
            have hwf : f₁ w = f w := Function.update_of_ne hne _ _
            rw [hwf]
            exact hb' w ⟨hw, hne⟩
          exact le_of_tendsto htend hev
        · have hzf : f₁ z = f z := Function.update_of_ne hza _ _
          rw [hzf]
          exact hb' z ⟨hz, hza⟩
      obtain ⟨g, hdg, hgeq, hgb⟩ := ih f₁ hdf₁ hbf₁
      refine ⟨g, hdg, ?_, hgb⟩
      intro z hz hzn
      have hza : z ≠ a := fun h => hzn (Finset.mem_insert.mpr (Or.inl h))
      have hzS : z ∉ S := fun h => hzn (Finset.mem_insert.mpr (Or.inr h))
      rw [hgeq z hz hzS]
      exact Function.update_of_ne hza _ _
    · have hVeq : V = U \ ((insert a S : Finset ℂ) : Set ℂ) := by
        ext z
        simp only [V, mem_diff, Finset.coe_insert, mem_insert_iff, Finset.mem_coe]
        constructor
        · rintro ⟨hzU, hzS⟩
          refine ⟨hzU, ?_⟩
          rintro (rfl | h)
          · exact haU hzU
          · exact hzS h
        · rintro ⟨hzU, hnot⟩
          exact ⟨hzU, fun h => hnot (Or.inr h)⟩
      obtain ⟨g, hdg, hgeq, hgb⟩ :=
        ih f (hd.mono (by rw [← hVeq])) (fun z hz => hb z (by rwa [← hVeq]))
      refine ⟨g, hdg, ?_, hgb⟩
      intro z hz hzn
      exact hgeq z hz (fun h => hzn (Finset.mem_insert_of_mem h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem regularizedL_partial_fraction_disk :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ∃ Z : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ closedBall (⟨2, t⟩ : ℂ) (33 / 20 : ℝ) ∧ regularizedL χ ρ = 0) ∧
        ∃ G : ℂ → ℂ,
          DifferentiableOn ℂ G (ball (⟨2, t⟩ : ℂ) (249 / 160 : ℝ)) ∧
          (∀ z ∈ ball (⟨2, t⟩ : ℂ) (249 / 160 : ℝ), ‖G z‖ ≤ C * logHeight q t) ∧
          (∀ s ∈ ball (⟨2, t⟩ : ℂ) (249 / 160 : ℝ), 1 < s.re →
            -logDeriv χ.LFunction s =
              principalFlag χ / (s - 1) + G s -
                ∑ ρ ∈ Z, (analyticOrderNatAt (regularizedL χ) ρ : ℂ) / (s - ρ)) := by
  let R : ℝ := 15 / 8
  let A : ℝ := 130200 / R
  have hR : 0 < R := by norm_num [R]
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨max 1 (13 * A), le_max_left _ _, ?_⟩
  intro q _ χ t
  let f := regularizedL χ
  let c : ℂ := ⟨2, t⟩
  let K : ℝ := 2 + |t|
  let B : ℝ := 900 * (q : ℝ) * K ^ 2
  let L : ℝ := logHeight q t
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hK2 : 2 ≤ K := le_add_of_nonneg_right (abs_nonneg t)
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hB2 : 2 ≤ B := by
    calc
      (2 : ℝ) ≤ 900 * 1 * 1 := by norm_num
      _ ≤ B := mul_le_mul (mul_le_mul_of_nonneg_left hq1 (by norm_num))
        (one_le_pow₀ hK1) zero_le_one (by positivity)
  have hReLower (w : ℂ) (hw : w ∈ closedBall c R) : (1 / 8 : ℝ) ≤ w.re := by
    have hDist := mem_closedBall_iff_norm.mp hw
    have hRe := abs_re_le_norm (w - c)
    rw [sub_re, show c.re = 2 from rfl] at hRe
    have hLower := neg_le_abs (w.re - 2)
    dsimp only [R] at hDist
    linarith
  have hcform : c = (2 : ℂ) + (t : ℂ) * I := by
    apply Complex.ext <;> simp [c, mul_re, mul_im]
  have hcnorm : ‖c‖ ≤ K := by
    rw [hcform]
    calc
      ‖(2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = K := by simp [K, norm_real, Real.norm_eq_abs]
  have hAnchor : (1 / 4 : ℝ) ≤ ‖f c‖ := norm_regularizedL_anchor χ t
  have hf0 : f c ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hAnchor)
  have hf : AnalyticOnNhd ℂ f (closedBall c R) := fun w _ => analytic_regularizedL χ w (mem_univ w)
  have hfB (w : ℂ) (hw : w ∈ closedBall c (24 / 25 * R)) : ‖f w‖ ≤ B * ‖f c‖ := by
    have hwBig := closedBall_subset_closedBall (show (24 / 25 : ℝ) * R ≤ R by norm_num [R]) hw
    have hDist := mem_closedBall_iff_norm.mp hwBig
    have hwNorm : 1 + ‖w‖ ≤ 3 * K := by
      dsimp only [R] at hDist
      linarith only [norm_le_norm_sub_add w c, hDist, hcnorm, hK2]
    have hGrowth : ‖f w‖ ≤ 25 * (q : ℝ) * (1 + ‖w‖) ^ 2 := by
      have hg := GoldbachGrhGrowth.norm_regularizedLFunction_le χ (hReLower w hwBig)
      by_cases hχ : χ = 1
      · simpa [f, regularizedL, hχ] using hg
      · simpa [f, regularizedL, hχ] using hg
    calc
      ‖f w‖ ≤ 25 * (q : ℝ) * (1 + ‖w‖) ^ 2 := hGrowth
      _ ≤ 25 * (q : ℝ) * (3 * K) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hwNorm 2) (by positivity)
      _ = B * (1 / 4 : ℝ) := by dsimp [B]; ring
      _ ≤ B * ‖f c‖ := mul_le_mul_of_nonneg_left hAnchor hB0.le
  obtain ⟨Z, hZ, _, hApprox⟩ :=
    GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk hR hf hf0 hB2 hfB
  have hLFormula : L = Real.log 2 + Real.log (q : ℝ) + Real.log K := by
    dsimp [L, logHeight, K]
    rw [Real.log_mul (by positivity) hK0.ne', Real.log_mul (by norm_num) hq0.ne']
  have hBLFormula : Real.log B = Real.log 900 + Real.log (q : ℝ) + 2 * Real.log K := by
    dsimp [B]
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hK0.ne'),
      Real.log_mul (by norm_num) hq0.ne', Real.log_pow]
    norm_num
  have hLog900 : Real.log 900 ≤ 10 * Real.log 2 := by
    calc
      Real.log 900 ≤ Real.log ((2 : ℝ) ^ (10 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hScaleLog : Real.log B ≤ 13 * L := by
    rw [hBLFormula, hLFormula]
    linarith only [hLog900, Real.log_nonneg hq1, Real.log_nonneg hK1,
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hZiff : ∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ closedBall c (33 / 20 : ℝ) ∧ f ρ = 0 := by
    intro ρ
    have hh : ρ ∈ Z ↔ ρ ∈ closedBall c (22 / 25 * R) ∧ f ρ = 0 := by
      change ρ ∈ (↑Z : Set ℂ) ↔ _
      rw [hZ]
      rfl
    convert hh using 1 <;> norm_num [R, c, f]
  let U : Set ℂ := ball c (249 / 160 : ℝ)
  let rawG : ℂ → ℂ := fun s =>
    -logDeriv f s + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)
  have hM0 : 0 ≤ max 1 (13 * A) * L :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans (logHeight_ge_one q t))
  have hrawDiff : DifferentiableOn ℂ rawG (U \ (Z : Set ℂ)) := by
    intro s hs
    have hsU : s ∈ closedBall c (33 / 20 : ℝ) := by
      have h1 : s ∈ closedBall c (249 / 160 : ℝ) := ball_subset_closedBall hs.1
      exact closedBall_subset_closedBall (by norm_num) h1
    have hfs : f s ≠ 0 := fun hz => hs.2 ((hZiff s).mpr ⟨hsU, hz⟩)
    have hd1 : DifferentiableAt ℂ (fun z => -logDeriv f z) s := by
      have haf : AnalyticAt ℂ f s := analytic_regularizedL χ s (mem_univ s)
      exact (haf.deriv.div haf hfs).neg.differentiableAt
    have hd2 : DifferentiableAt ℂ (fun z => ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) s := by
      apply DifferentiableAt.fun_sum
      intro ρ hρ
      have hne : s - ρ ≠ 0 := sub_ne_zero.mpr (fun he => hs.2 (he ▸ hρ))
      exact (differentiableAt_const _).div ((differentiableAt_id).sub (differentiableAt_const _)) hne
    exact (hd1.add hd2).differentiableWithinAt
  have hrawBound : ∀ s ∈ U \ (Z : Set ℂ), ‖rawG s‖ ≤ max 1 (13 * A) * L := by
    intro s hs
    have hsC : s ∈ closedBall c (83 / 100 * R) := by
      have h1 : s ∈ closedBall c (249 / 160 : ℝ) := ball_subset_closedBall hs.1
      convert h1 using 1 <;> norm_num [R]
    have hsZ : s ∈ closedBall c (33 / 20 : ℝ) :=
      closedBall_subset_closedBall (by norm_num [R]) hsC
    have hfs : f s ≠ 0 := fun hz => hs.2 ((hZiff s).mpr ⟨hsZ, hz⟩)
    have hraw_eq : rawG s = -(logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)) := by
      dsimp [rawG]; ring
    rw [hraw_eq, norm_neg]
    calc
      ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖
          ≤ A * Real.log B := hApprox s hsC hfs
      _ ≤ 13 * A * L := by nlinarith [hA]
      _ ≤ max 1 (13 * A) * L :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (logHeight_ge_one q t))
  obtain ⟨G, hGdiff, hGeq, hGbound⟩ :=
    removable_singularity_finset isOpen_ball Z rawG hM0 hrawDiff hrawBound
  refine ⟨Z, hZiff, G, hGdiff, hGbound, ?_⟩
  intro s hs hs1
  have hsne1 : s ≠ 1 := by
    intro he; have := congrArg Complex.re he; simp at this; linarith
  have hLne : χ.LFunction s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hsne1) hs1.le
  have hsNotZ : s ∉ Z := fun hz =>
    regularizedL_ne_zero_right χ hs1 ((hZiff s).mp hz).2
  have hGs : G s = rawG s := hGeq s hs hsNotZ
  have hld := logDeriv_regularizedL_eq χ hsne1 hLne
  dsimp [f, rawG] at hGs
  rw [hGs, hld]
  ring

lemma regularizedL_re_logDeriv_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ),
      1 < σ → σ ≤ 3 / 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ closedBall (⟨2, t⟩ : ℂ) (33 / 20 : ℝ) ∧ regularizedL χ ρ = 0) ∧
        ∀ U : Finset ℂ, U ⊆ Z →
          (-logDeriv χ.LFunction (⟨σ, t⟩ : ℂ)).re ≤
            (principalFlag χ / ((⟨σ, t⟩ : ℂ) - 1)).re + C * logHeight q t -
              ∑ ρ ∈ U, (analyticOrderNatAt (regularizedL χ) ρ : ℝ) *
                ((1 : ℂ) / ((⟨σ, t⟩ : ℂ) - ρ)).re := by
  obtain ⟨C, hC, hpf⟩ := regularizedL_partial_fraction_disk
  refine ⟨C, hC, ?_⟩
  intro q _ χ σ t hσ1 hσ2
  obtain ⟨Z, hZ, G, _, hGb, hGeq⟩ := hpf q χ t
  refine ⟨Z, hZ, ?_⟩
  intro U hUZ
  let s : ℂ := ⟨σ, t⟩
  have hsU : s ∈ ball (⟨2, t⟩ : ℂ) (249 / 160 : ℝ) := by
    rw [mem_ball, dist_eq_norm]
    have he : s - (⟨2, t⟩ : ℂ) = ((σ - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [s]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have heq := hGeq s hsU (by simpa [s] using hσ1)
  have hre := congrArg Complex.re heq
  rw [Complex.sub_re, Complex.add_re, Complex.re_sum] at hre
  have hGre : (G s).re ≤ C * logHeight q t := (Complex.re_le_norm _).trans (hGb s hsU)
  have hnonneg : ∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (regularizedL χ) ρ : ℂ) / (s - ρ)).re := by
    intro ρ hρ
    have hρre : ρ.re ≤ 1 := by
      by_contra! hgt
      exact regularizedL_ne_zero_right χ hgt ((hZ ρ).mp hρ).2
    rw [Complex.div_re]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero, sub_re]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by dsimp [s]; linarith)) (Complex.normSq_nonneg _)
  have hsum_ge :
      (∑ ρ ∈ U, ((analyticOrderNatAt (regularizedL χ) ρ : ℂ) / (s - ρ)).re) ≤
        ∑ ρ ∈ Z, ((analyticOrderNatAt (regularizedL χ) ρ : ℂ) / (s - ρ)).re :=
    Finset.sum_le_sum_of_subset_of_nonneg hUZ (fun ρ hρ _ => hnonneg ρ hρ)
  have hterm : ∀ ρ ∈ U,
      ((analyticOrderNatAt (regularizedL χ) ρ : ℂ) / (s - ρ)).re =
        (analyticOrderNatAt (regularizedL χ) ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re := by
    intro ρ _
    rw [show (analyticOrderNatAt (regularizedL χ) ρ : ℂ) / (s - ρ) =
      ((analyticOrderNatAt (regularizedL χ) ρ : ℝ) : ℂ) * ((1 : ℂ) / (s - ρ)) by
        push_cast; ring, Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl hterm] at hsum_ge
  linarith

/-! ### Part 2C: Page Zero-Free Region, Simplicity, and Landau Uniqueness -/

lemma neg_logDeriv_LFunction_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv χ.LFunction s =
      LSeries ((fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
  have h1 : χ.LFunction =ᶠ[𝓝 s] LSeries (fun n : ℕ => χ (n : ZMod q)) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have hd : deriv χ.LFunction s = deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s := h1.deriv_eq
  have hv : χ.LFunction s = LSeries (fun n : ℕ => χ (n : ZMod q)) s :=
    DirichletCharacter.LFunction_eq_LSeries χ hs
  rw [logDeriv_apply, hd, hv, ← neg_div, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

lemma norm_dirChar_eq_one_of_isUnit {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ZMod q} (hu : IsUnit x) : ‖χ x‖ = 1 := by
  have h1 : ‖χ x‖ ≤ 1 := χ.norm_le_one x
  have h2 : ‖χ⁻¹ x‖ ≤ 1 := (χ⁻¹).norm_le_one x
  have hprod : χ x * χ⁻¹ x = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
  have hge : 1 ≤ ‖χ x‖ := by
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖χ x * χ⁻¹ x‖ := by rw [hprod]
      _ = ‖χ x‖ * ‖χ⁻¹ x‖ := norm_mul _ _
      _ ≤ ‖χ x‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖χ x‖ := mul_one _
  exact le_antisymm h1 hge

lemma three_four_one_logDeriv_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ : ℂ)).re +
      4 * (-logDeriv χ.LFunction (⟨σ, t⟩ : ℂ)).re +
      (-logDeriv (χ ^ 2).LFunction (⟨σ, 2 * t⟩ : ℂ)).re := by
  rw [neg_logDeriv_LFunction_eq_LSeries (1 : DirichletCharacter ℂ q) (by simpa using hσ),
    neg_logDeriv_LFunction_eq_LSeries χ (by simpa using hσ),
    neg_logDeriv_LFunction_eq_LSeries (χ ^ 2) (by simpa using hσ)]
  have hs0 : LSeriesSummable ((fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt 1 (by simpa using hσ)
  have hs1 : LSeriesSummable ((fun n : ℕ => χ (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (⟨σ, t⟩ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa using hσ)
  have hs2 : LSeriesSummable ((fun n : ℕ => (χ ^ 2) (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (⟨σ, 2 * t⟩ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) (by simpa using hσ)
  change 0 ≤ 3 * (∑' n, LSeries.term _ (σ : ℂ) n).re +
    4 * (∑' n, LSeries.term _ (⟨σ, t⟩ : ℂ) n).re +
    (∑' n, LSeries.term _ (⟨σ, 2 * t⟩ : ℂ) n).re
  rw [Complex.re_tsum hs0, Complex.re_tsum hs1, Complex.re_tsum hs2]
  have hre0 : Summable (fun n => (LSeries.term ((fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) n).re) :=
    (Complex.reCLM.summable hs0)
  have hre1 : Summable (fun n => (LSeries.term ((fun n : ℕ => χ (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (⟨σ, t⟩ : ℂ) n).re) :=
    (Complex.reCLM.summable hs1)
  have hre2 : Summable (fun n => (LSeries.term ((fun n : ℕ => (χ ^ 2) (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (⟨σ, 2 * t⟩ : ℂ) n).re) :=
    (Complex.reCLM.summable hs2)
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hre0.mul_left 3) (hre1.mul_left 4),
    ← Summable.tsum_add ((hre0.mul_left 3).add (hre1.mul_left 4)) hre2]
  apply tsum_nonneg
  intro n
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hu : IsUnit (n : ZMod q)
    · let z : ℂ := χ (n : ZMod q) * Complex.exp (-(((t * Real.log n : ℝ) : ℂ) * I))
      have hz1 : ‖z‖ = 1 := by
        dsimp [z]
        rw [norm_mul, norm_dirChar_eq_one_of_isUnit χ hu, one_mul,
          show -(((t * Real.log n : ℝ) : ℂ) * I) = ((-(t * Real.log n) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have h := Complex.sq_norm z
        rw [hz1, one_pow, Complex.normSq_apply] at h
        nlinarith
      have hcpow (y : ℝ) : (n : ℂ) ^ (⟨σ, y⟩ : ℂ) =
          ((n : ℝ) ^ σ : ℝ) * Complex.exp (((y * Real.log n : ℝ) : ℂ) * I) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          show (⟨σ, y⟩ : ℂ) = (σ : ℂ) + (y : ℂ) * I by apply Complex.ext <;> simp,
          mul_add, Complex.exp_add, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnpos.le,
          ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hnpos]
        congr 2
        push_cast; ring
      have h0 : ((1 : DirichletCharacter ℂ q) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) /
          (n : ℂ) ^ (σ : ℂ)).re = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
        rw [MulChar.one_apply hu, one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hnpos.le,
          ← Complex.ofReal_div, Complex.ofReal_re]
      have h1 : (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) /
          (n : ℂ) ^ (⟨σ, t⟩ : ℂ)).re = (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * z.re := by
        rw [hcpow t, show χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) /
            (((n : ℝ) ^ σ : ℝ) * Complex.exp (((t * Real.log n : ℝ) : ℂ) * I)) =
            ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) * z by
              dsimp [z]
              rw [Complex.exp_neg]
              push_cast
              have hne1 : (((n : ℝ) ^ σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hnpos σ).ne'
              have hne2 : Complex.exp (((t * Real.log n : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
              field_simp [hne1, hne2]]
        rw [Complex.re_ofReal_mul]
      have h2 : ((χ ^ 2) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) /
          (n : ℂ) ^ (⟨σ, 2 * t⟩ : ℂ)).re =
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * (z ^ 2).re := by
        have hz2 : z ^ 2 = (χ ^ 2) (n : ZMod q) * Complex.exp (-(((2 * t * Real.log n : ℝ) : ℂ) * I)) := by
          dsimp [z]
          rw [mul_pow, ← Complex.exp_nat_mul, pow_two, pow_two, MulChar.mul_apply]
          congr 2
          push_cast; ring
        rw [hcpow (2 * t), show (χ ^ 2) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) /
            (((n : ℝ) ^ σ : ℝ) * Complex.exp (((2 * t * Real.log n : ℝ) : ℂ) * I)) =
            ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) * z ^ 2 by
              rw [hz2, Complex.exp_neg]
              push_cast
              have hne1 : (((n : ℝ) ^ σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hnpos σ).ne'
              have hne2 : Complex.exp (((2 * t * Real.log n : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
              field_simp [hne1, hne2]]
        rw [Complex.re_ofReal_mul]
      have hz2re : (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
        rw [pow_two, Complex.mul_re]
        nlinarith [hzsq]
      rw [h0, h1, h2, hz2re]
      have hfac : 3 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) +
          4 * ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * z.re) +
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * (2 * z.re ^ 2 - 1) =
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * (2 * (1 + z.re) ^ 2) := by ring
      rw [hfac]
      exact mul_nonneg (div_nonneg hΛ (Real.rpow_nonneg hnpos.le _)) (by positivity)
    · simp only [MulChar.map_nonunit _ hu, zero_mul, zero_div, Complex.zero_re, mul_zero, add_zero]
      exact le_rfl

lemma quadratic_char_conj {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (x : ZMod q) :
    starRingEnd ℂ (χ x) = χ x := by
  by_cases hu : IsUnit x
  · have hsq : χ x * χ x = 1 := by
      have h := congrArg (fun f : DirichletCharacter ℂ q => f x) hχ2
      simpa [pow_two, MulChar.mul_apply, MulChar.one_apply hu] using h
    rcases mul_self_eq_one_iff.mp hsq with h | h <;> simp [h]
  · simp [MulChar.map_nonunit _ hu]

lemma hasDerivAt_conj_conj {f : ℂ → ℂ} {s d : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ s)) :
    HasDerivAt (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ d) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := hasDerivAt_iff_tendsto_slope.mp hf
  have htend : Tendsto (fun z : ℂ => starRingEnd ℂ z) (𝓝[≠] s) (𝓝[≠] (starRingEnd ℂ s)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
    exact fun h => hz ((starRingEnd ℂ).injective h)
  have hcomp : Tendsto (fun z => starRingEnd ℂ (slope f (starRingEnd ℂ s) (starRingEnd ℂ z)))
      (𝓝[≠] s) (𝓝 (starRingEnd ℂ d)) :=
    (Complex.continuous_conj.tendsto d).comp (h1.comp htend)
  refine hcomp.congr fun z => ?_
  simp only [slope_def_field, map_div₀, map_sub, Complex.conj_conj]

set_option maxHeartbeats 1200000 in
lemma regularizedL_conj_of_sq_eq_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ2 : χ ^ 2 = 1) (s : ℂ) :
    regularizedL χ (starRingEnd ℂ s) = starRingEnd ℂ (regularizedL χ s) := by
  let g : ℂ → ℂ := fun z => starRingEnd ℂ (regularizedL χ (starRingEnd ℂ z))
  have hg_an : AnalyticOnNhd ℂ g univ := by
    intro z _
    have hd : ∀ w : ℂ, DifferentiableAt ℂ g w := fun w =>
      (hasDerivAt_conj_conj
        ((analytic_regularizedL χ (starRingEnd ℂ w) (mem_univ _)).differentiableAt.hasDerivAt)).differentiableAt
    exact (Differentiable.differentiableOn hd).analyticOnNhd isOpen_univ z (mem_univ z)
  have heq : ∀ z : ℂ, 1 < z.re → regularizedL χ z = g z := by
    intro z hz
    have hzc : 1 < (starRingEnd ℂ z).re := by simpa using hz
    have hL : ∀ w : ℂ, 1 < w.re →
        starRingEnd ℂ (χ.LFunction (starRingEnd ℂ w)) = χ.LFunction w := by
      intro w hw
      have hwc : 1 < (starRingEnd ℂ w).re := by simpa using hw
      rw [DirichletCharacter.LFunction_eq_LSeries χ hw,
        DirichletCharacter.LFunction_eq_LSeries χ hwc, LSeries, LSeries, Complex.conj_tsum]
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn, map_div₀]
        rw [quadratic_char_conj hχ2 (n : ZMod q)]
        congr 1
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          ← Complex.exp_conj, map_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnpos.le,
          Complex.conj_ofReal, Complex.conj_conj]
    by_cases hχ1 : χ = 1
    · subst hχ1
      have hzne1 : z ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hzcn : starRingEnd ℂ z ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      simp only [g, regularizedL, ite_true, LFunctionTrivChar₁,
        Function.update_of_ne hzne1, Function.update_of_ne hzcn, map_mul, map_sub, map_one,
        Complex.conj_conj]
      rw [hL z hz]
    · simp only [g, regularizedL, hχ1, ite_false]
      exact (hL z hz).symm
  have h2 : (2 : ℂ) ∈ univ := mem_univ _
  have hev : regularizedL χ =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [(continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with z hz
    exact heq z hz
  have hall := (analytic_regularizedL χ).eqOn_of_preconnected_of_eventuallyEq hg_an
    isPreconnected_univ h2 hev (mem_univ (starRingEnd ℂ s))
  simpa [g, Complex.conj_conj] using hall

lemma quad_pair_logDeriv_nonneg {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ2 : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ : ℂ)).re +
      (-logDeriv χ.LFunction (σ : ℂ)).re := by
  rw [neg_logDeriv_LFunction_eq_LSeries (1 : DirichletCharacter ℂ q) (by simpa using hσ),
    neg_logDeriv_LFunction_eq_LSeries χ (by simpa using hσ)]
  have hs0 : LSeriesSummable ((fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ q) (by simpa using hσ)
  have hs1 : LSeriesSummable ((fun n : ℕ => χ (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa using hσ)
  have hr0 : Summable (fun n => (LSeries.term ((fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs0
  have hr1 : Summable (fun n => (LSeries.term ((fun n : ℕ => χ (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  change 0 ≤ (∑' n, LSeries.term _ (σ : ℂ) n).re + (∑' n, LSeries.term _ (σ : ℂ) n).re
  rw [Complex.re_tsum hs0, Complex.re_tsum hs1, ← Summable.tsum_add hr0 hr1]
  apply tsum_nonneg
  intro n
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hu : IsUnit (n : ZMod q)
    · have hsq : χ (n : ZMod q) * χ (n : ZMod q) = 1 := by
        have h := congrArg (fun f : DirichletCharacter ℂ q => f (n : ZMod q)) hχ2
        simpa [pow_two, MulChar.mul_apply, MulChar.one_apply hu] using h
      rw [MulChar.one_apply hu, one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hnpos.le,
        ← Complex.ofReal_div, Complex.ofReal_re]
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · rw [h, one_mul, ← Complex.ofReal_div, Complex.ofReal_re]
        exact add_nonneg (div_nonneg hΛ (Real.rpow_nonneg hnpos.le _))
          (div_nonneg hΛ (Real.rpow_nonneg hnpos.le _))
      · rw [h, neg_one_mul, neg_div, Complex.neg_re, ← Complex.ofReal_div, Complex.ofReal_re]
        linarith
    · simp only [MulChar.map_nonunit _ hu, zero_mul, zero_div, Complex.zero_re, add_zero]
      exact le_rfl

lemma quad_four_logDeriv_nonneg {q : ℕ} [NeZero q] {χ₁ χ₂ : DirichletCharacter ℂ q}
    (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ : ℂ)).re +
      (-logDeriv χ₁.LFunction (σ : ℂ)).re +
      (-logDeriv χ₂.LFunction (σ : ℂ)).re +
      (-logDeriv (χ₁ * χ₂).LFunction (σ : ℂ)).re := by
  rw [neg_logDeriv_LFunction_eq_LSeries (1 : DirichletCharacter ℂ q) (by simpa using hσ),
    neg_logDeriv_LFunction_eq_LSeries χ₁ (by simpa using hσ),
    neg_logDeriv_LFunction_eq_LSeries χ₂ (by simpa using hσ),
    neg_logDeriv_LFunction_eq_LSeries (χ₁ * χ₂) (by simpa using hσ)]
  have hs0 : LSeriesSummable ((fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ q) (by simpa using hσ)
  have hs1 : LSeriesSummable ((fun n : ℕ => χ₁ (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ (by simpa using hσ)
  have hs2 : LSeriesSummable ((fun n : ℕ => χ₂ (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ (by simpa using hσ)
  have hs3 : LSeriesSummable ((fun n : ℕ => (χ₁ * χ₂) (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ₁ * χ₂) (by simpa using hσ)
  have hr0 : Summable (fun n => (LSeries.term ((fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs0
  have hr1 : Summable (fun n => (LSeries.term ((fun n : ℕ => χ₁ (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  have hr2 : Summable (fun n => (LSeries.term ((fun n : ℕ => χ₂ (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs2
  have hr3 : Summable (fun n => (LSeries.term ((fun n : ℕ => (χ₁ * χ₂) (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs3
  change 0 ≤ (∑' n, LSeries.term _ (σ : ℂ) n).re + (∑' n, LSeries.term _ (σ : ℂ) n).re +
    (∑' n, LSeries.term _ (σ : ℂ) n).re + (∑' n, LSeries.term _ (σ : ℂ) n).re
  rw [Complex.re_tsum hs0, Complex.re_tsum hs1, Complex.re_tsum hs2, Complex.re_tsum hs3,
    ← Summable.tsum_add hr0 hr1, ← Summable.tsum_add (hr0.add hr1) hr2,
    ← Summable.tsum_add ((hr0.add hr1).add hr2) hr3]
  apply tsum_nonneg
  intro n
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hu : IsUnit (n : ZMod q)
    · have hsq1 : χ₁ (n : ZMod q) * χ₁ (n : ZMod q) = 1 := by
        have h := congrArg (fun f : DirichletCharacter ℂ q => f (n : ZMod q)) h1
        simpa [pow_two, MulChar.mul_apply, MulChar.one_apply hu] using h
      have hsq2 : χ₂ (n : ZMod q) * χ₂ (n : ZMod q) = 1 := by
        have h := congrArg (fun f : DirichletCharacter ℂ q => f (n : ZMod q)) h2
        simpa [pow_two, MulChar.mul_apply, MulChar.one_apply hu] using h
      rw [MulChar.one_apply hu, MulChar.mul_apply, one_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow hnpos.le]
      rcases mul_self_eq_one_iff.mp hsq1 with h1v | h1v <;>
        rcases mul_self_eq_one_iff.mp hsq2 with h2v | h2v <;>
        simp only [h1v, h2v, one_mul, neg_one_mul, mul_neg_one, neg_neg, neg_div,
          Complex.neg_re, ← Complex.ofReal_div, Complex.ofReal_re]
      · have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ :=
          div_nonneg hΛ (Real.rpow_nonneg hnpos.le _)
        linarith
      · linarith
      · linarith
      · linarith
    · simp only [MulChar.map_nonunit _ hu, zero_mul, zero_div, Complex.zero_re, add_zero]
      exact le_rfl

set_option maxHeartbeats 2500000 in
theorem page_zero_free_all :
    ∃ c_P : ℝ, 0 < c_P ∧ c_P ≤ 1 / 16 ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        regularizedL χ ρ = 0 → (χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
          c_P / logHeight q ρ.im ≤ 1 - ρ.re) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
        χ ≠ 1 → χ ^ 2 = 1 → regularizedL χ (β : ℂ) = 0 →
        1 - β ≤ c_P / logHeight q 0 →
          analyticOrderNatAt (regularizedL χ) (β : ℂ) = 1) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β₁ β₂ : ℝ),
        χ ≠ 1 → χ ^ 2 = 1 →
        regularizedL χ (β₁ : ℂ) = 0 → regularizedL χ (β₂ : ℂ) = 0 →
        β₁ ≠ β₂ →
          c_P / logHeight q 0 < max (1 - β₁) (1 - β₂)) ∧
      (∀ (q : ℕ) [NeZero q] (χ₁ χ₂ : DirichletCharacter ℂ q) (β₁ β₂ : ℝ),
        χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ * χ₂ ≠ 1 → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
        regularizedL χ₁ (β₁ : ℂ) = 0 → regularizedL χ₂ (β₂ : ℂ) = 0 →
          c_P / logHeight q 0 < max (1 - β₁) (1 - β₂)) := by
  obtain ⟨C, hC, hre⟩ := regularizedL_re_logDeriv_le
  let c_P : ℝ := 1 / (800 * C)
  have hcP : 0 < c_P := by dsimp [c_P]; positivity
  have hcP16 : c_P ≤ 1 / 16 := by
    dsimp [c_P]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog2t (q : ℕ) [NeZero q] (t : ℝ) : logHeight q (2 * t) ≤ 2 * logHeight q t := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have ht0 : 0 ≤ |t| := abs_nonneg t
    have h1 : 2 * (q : ℝ) * (2 + |2 * t|) ≤ (2 * (q : ℝ) * (2 + |t|)) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    have hpos : 0 < 2 * (q : ℝ) * (2 + |2 * t|) := by positivity
    simpa [logHeight, Real.log_pow] using Real.log_le_log hpos h1
  have hlog0 (q : ℕ) [NeZero q] (t : ℝ) : logHeight q 0 ≤ logHeight q t :=
    logHeight_mono_abs q (by simp [abs_nonneg])
  refine ⟨c_P, hcP, hcP16, ?_, ?_, ?_, ?_⟩
  · -- Part 1: complex character or non-real zero
    intro q _ χ ρ hzero hcase
    have hL1 : 1 ≤ logHeight q ρ.im := logHeight_ge_one q ρ.im
    have hL0 : 0 < logHeight q ρ.im := zero_lt_one.trans_le hL1
    have hρ1 : ρ.re ≤ 1 := by
      by_contra! hgt
      exact regularizedL_ne_zero_right χ hgt hzero
    by_contra! hlt
    let L : ℝ := logHeight q ρ.im
    let η : ℝ := 1 / (40 * C * L)
    have hη : 0 < η := by dsimp [η]; positivity
    have hη_le : η ≤ 1 / 40 := by
      dsimp [η]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hε : 1 - ρ.re < η / 20 := by
      dsimp [c_P, η] at hlt ⊢
      have he : 1 / (800 * C) / L = 1 / (40 * C * L) / 20 := by ring
      linarith
    have hρ_mem : ρ ∈ closedBall (⟨2, ρ.im⟩ : ℂ) (33 / 20 : ℝ) := by
      rw [mem_closedBall, dist_eq_norm]
      have he : ρ - (⟨2, ρ.im⟩ : ℂ) = ((ρ.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hρ_ord : (1 : ℝ) ≤ analyticOrderNatAt (regularizedL χ) ρ := by
      exact_mod_cast (regularizedL_analyticOrderNatAt_pos_iff χ ρ).mpr hzero
    have hcase_341 : (χ ^ 2 ≠ 1 ∨ 4 * η ≤ |ρ.im|) → False := by
      intro h341
      let σ : ℝ := 1 + η
      have hσ1 : 1 < σ := by dsimp [σ]; linarith
      have hσ2 : σ ≤ 3 / 2 := by dsimp [σ]; linarith
      obtain ⟨Z0, _, hZ0⟩ := hre q 1 σ 0 hσ1 hσ2
      obtain ⟨Z1, hZ1, hZ1b⟩ := hre q χ σ ρ.im hσ1 hσ2
      obtain ⟨Z2, _, hZ2⟩ := hre q (χ ^ 2) σ (2 * ρ.im) hσ1 hσ2
      have hb0 := hZ0 ∅ (Finset.empty_subset _)
      have hb1 := hZ1b {ρ} (Finset.singleton_subset_iff.mpr ((hZ1 ρ).mpr ⟨hρ_mem, hzero⟩))
      have hb2 := hZ2 ∅ (Finset.empty_subset _)
      simp only [Finset.sum_empty, sub_zero, Finset.sum_singleton] at hb0 hb1 hb2
      have hp0 : (principalFlag (1 : DirichletCharacter ℂ q) / ((⟨σ, 0⟩ : ℂ) - 1)).re = 1 / η := by
        simp only [principalFlag, ite_true]
        have he : (⟨σ, 0⟩ : ℂ) - 1 = (η : ℂ) := by apply Complex.ext <;> simp [σ]
        rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      have hp1 : (principalFlag χ / ((⟨σ, ρ.im⟩ : ℂ) - 1)).re ≤ 1 / (16 * η) := by
        by_cases hχ1 : χ = 1
        · subst hχ1
          have hbig : 4 * η ≤ |ρ.im| := h341.resolve_left (by simp)
          simp only [principalFlag, ite_true]
          have he : (⟨σ, ρ.im⟩ : ℂ) - 1 = ⟨η, ρ.im⟩ := by apply Complex.ext <;> simp [σ]
          rw [he, Complex.div_re]
          simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, zero_div, add_zero,
            Complex.normSq_apply]
          have hden : 16 * η ^ 2 ≤ η * η + ρ.im * ρ.im := by
            have : (4 * η) ^ 2 ≤ |ρ.im| ^ 2 := pow_le_pow_left₀ (by positivity) hbig 2
            rw [sq_abs] at this
            nlinarith
          have hden_pos : 0 < η * η + ρ.im * ρ.im := by nlinarith
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          nlinarith
        · simp only [principalFlag, hχ1, ite_false, zero_div, Complex.zero_re]
          positivity
      have hp2 : (principalFlag (χ ^ 2) / ((⟨σ, 2 * ρ.im⟩ : ℂ) - 1)).re ≤ 1 / (64 * η) := by
        by_cases hχ2 : χ ^ 2 = 1
        · have hbig : 4 * η ≤ |ρ.im| := h341.resolve_left (fun h => h hχ2)
          simp only [principalFlag, hχ2, ite_true]
          have he : (⟨σ, 2 * ρ.im⟩ : ℂ) - 1 = ⟨η, 2 * ρ.im⟩ := by apply Complex.ext <;> simp [σ]
          rw [he, Complex.div_re]
          simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, zero_div, add_zero,
            Complex.normSq_apply]
          have hden : 64 * η ^ 2 ≤ η * η + (2 * ρ.im) * (2 * ρ.im) := by
            have : (4 * η) ^ 2 ≤ |ρ.im| ^ 2 := pow_le_pow_left₀ (by positivity) hbig 2
            rw [sq_abs] at this
            nlinarith
          have hden_pos : 0 < η * η + (2 * ρ.im) * (2 * ρ.im) := by nlinarith
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          nlinarith
        · simp only [principalFlag, hχ2, ite_false, zero_div, Complex.zero_re]
          positivity
      have hterm1 : 1 / (η + (1 - ρ.re)) ≤
          (analyticOrderNatAt (regularizedL χ) ρ : ℝ) *
            ((1 : ℂ) / ((⟨σ, ρ.im⟩ : ℂ) - ρ)).re := by
        have he : (⟨σ, ρ.im⟩ : ℂ) - ρ = ((η + (1 - ρ.re) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [σ] <;> ring
        rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
        exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hρ_ord (by positivity))
      have hterm1_ge : 20 / (21 * η) ≤ 1 / (η + (1 - ρ.re)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hpos := three_four_one_logDeriv_nonneg χ hσ1 ρ.im
      have hσ_eq : (σ : ℂ) = (⟨σ, 0⟩ : ℂ) := by apply Complex.ext <;> simp
      rw [hσ_eq] at hpos
      have hCL : C * L = 1 / (40 * η) := by dsimp [η]; field_simp
      have hL0le : logHeight q 0 ≤ L := hlog0 q ρ.im
      have hL2le : logHeight q (2 * ρ.im) ≤ 2 * L := hlog2t q ρ.im
      have h0' : (-logDeriv (1 : DirichletCharacter ℂ q).LFunction (⟨σ, 0⟩ : ℂ)).re ≤
          1 / η + C * L := by
        rw [hp0] at hb0
        nlinarith [mul_le_mul_of_nonneg_left hL0le (by positivity : 0 ≤ C)]
      have h1' : (-logDeriv χ.LFunction (⟨σ, ρ.im⟩ : ℂ)).re ≤
          1 / (16 * η) + C * L - 20 / (21 * η) := by
        linarith
      have h2' : (-logDeriv (χ ^ 2).LFunction (⟨σ, 2 * ρ.im⟩ : ℂ)).re ≤
          1 / (64 * η) + C * (2 * L) := by
        nlinarith [mul_le_mul_of_nonneg_left hL2le (by positivity : 0 ≤ C)]
      have hsum : 0 ≤ 3 * (1 / η + C * L) +
          4 * (1 / (16 * η) + C * L - 20 / (21 * η)) +
          (1 / (64 * η) + C * (2 * L)) := by linarith
      have halg : 3 * (1 / η + C * L) +
          4 * (1 / (16 * η) + C * L - 20 / (21 * η)) +
          (1 / (64 * η) + C * (2 * L)) = -(2143 / (6720 * η)) := by
        rw [show C * (2 * L) = 2 * (C * L) by ring, hCL]
        field_simp
        ring
      rw [halg] at hsum
      have hneg : 0 < 2143 / (6720 * η) := by positivity
      linarith
    by_cases hχ2 : χ ^ 2 = 1
    · by_cases hbig : 4 * η ≤ |ρ.im|
      · exact hcase_341 (Or.inr hbig)
      · push Not at hbig
        have him_ne : ρ.im ≠ 0 := hcase.resolve_left (fun h => h hχ2)
        let ρc : ℂ := starRingEnd ℂ ρ
        have hρc_zero : regularizedL χ ρc = 0 := by
          dsimp [ρc]
          rw [regularizedL_conj_of_sq_eq_one hχ2, hzero, map_zero]
        have hne_conj : ρ ≠ ρc := by
          intro h
          have hi := congrArg Complex.im h
          simp [ρc] at hi
          exact him_ne (by linarith)
        let σ : ℝ := 1 + 8 * η
        have hσ1 : 1 < σ := by dsimp [σ]; linarith
        have hσ2 : σ ≤ 3 / 2 := by dsimp [σ]; linarith
        have hmem_ball (z : ℂ) (hzre : z.re = ρ.re) (hzim : |z.im| = |ρ.im|) :
            z ∈ closedBall (⟨2, 0⟩ : ℂ) (33 / 20 : ℝ) := by
          rw [mem_closedBall, dist_eq_norm]
          apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 33 / 20)).mp
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [sub_re, sub_im, hzre, sub_zero]
          have h1 : (ρ.re - 2) ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by
            nlinarith [hη_le, hε, hρ1]
          have h2 : z.im ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
            have : |z.im| ≤ 1 / 10 := by linarith [hzim, hbig, hη_le]
            have := pow_le_pow_left₀ (abs_nonneg _) this 2
            simpa [sq_abs] using this
          nlinarith
        have hρ_in : ρ ∈ closedBall (⟨2, 0⟩ : ℂ) (33 / 20 : ℝ) := hmem_ball ρ rfl rfl
        have hρc_in : ρc ∈ closedBall (⟨2, 0⟩ : ℂ) (33 / 20 : ℝ) :=
          hmem_ball ρc (by simp [ρc]) (by simp [ρc])
        have hterm (z : ℂ) (hzre : z.re = ρ.re) (hzim : |z.im| = |ρ.im|) :
            8 / (81 * η) ≤ ((1 : ℂ) / ((⟨σ, 0⟩ : ℂ) - z)).re := by
          rw [Complex.div_re]
          simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, zero_div, add_zero,
            Complex.normSq_apply, sub_re, sub_im, zero_sub, neg_mul_neg, hzre]
          have hnum : 8 * η ≤ σ - ρ.re := by dsimp [σ]; linarith
          have hnum_up : σ - ρ.re ≤ (161 / 20 : ℝ) * η := by dsimp [σ]; linarith
          have him_sq : z.im * z.im ≤ 16 * η ^ 2 := by
            have h1 : |z.im| ≤ 4 * η := by linarith [hzim, hbig]
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            rw [sq_abs] at h2
            nlinarith
          have hden_up : (σ - ρ.re) * (σ - ρ.re) + z.im * z.im ≤ 81 * η ^ 2 := by nlinarith
          have hden_pos : 0 < (σ - ρ.re) * (σ - ρ.re) + z.im * z.im := by nlinarith
          rw [div_le_div_iff₀ (by positivity) hden_pos]
          nlinarith
        have hord1 : (1 : ℝ) ≤ analyticOrderNatAt (regularizedL χ) ρ := hρ_ord
        have hord2 : (1 : ℝ) ≤ analyticOrderNatAt (regularizedL χ) ρc := by
          exact_mod_cast (regularizedL_analyticOrderNatAt_pos_iff χ ρc).mpr hρc_zero
        obtain ⟨Zχ, hZχ, hZχb⟩ := hre q χ σ 0 hσ1 hσ2
        have hUsub : ({ρ, ρc} : Finset ℂ) ⊆ Zχ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (hZχ _).mpr ⟨hρ_in, hzero⟩
          · rw [Finset.mem_singleton.mp hz']
            exact (hZχ _).mpr ⟨hρc_in, hρc_zero⟩
        have hbχ := hZχb {ρ, ρc} hUsub
        rw [Finset.sum_pair hne_conj] at hbχ
        have hsum_pair : 16 / (81 * η) ≤
            (analyticOrderNatAt (regularizedL χ) ρ : ℝ) * ((1 : ℂ) / ((⟨σ, 0⟩ : ℂ) - ρ)).re +
            (analyticOrderNatAt (regularizedL χ) ρc : ℝ) * ((1 : ℂ) / ((⟨σ, 0⟩ : ℂ) - ρc)).re := by
          have ht1 := hterm ρ rfl rfl
          have ht2 := hterm ρc (by simp [ρc]) (by simp [ρc])
          have hm1 : 8 / (81 * η) ≤ (analyticOrderNatAt (regularizedL χ) ρ : ℝ) *
              ((1 : ℂ) / ((⟨σ, 0⟩ : ℂ) - ρ)).re :=
            (one_mul _).symm.trans_le (mul_le_mul hord1 ht1 (by positivity) (by linarith))
          have hm2 : 8 / (81 * η) ≤ (analyticOrderNatAt (regularizedL χ) ρc : ℝ) *
              ((1 : ℂ) / ((⟨σ, 0⟩ : ℂ) - ρc)).re :=
            (one_mul _).symm.trans_le (mul_le_mul hord2 ht2 (by positivity) (by linarith))
          have hadd : 8 / (81 * η) + 8 / (81 * η) = 16 / (81 * η) := by ring
          linarith
        have hCL : C * L = 1 / (40 * η) := by dsimp [η]; field_simp
        have hL0le : logHeight q 0 ≤ L := hlog0 q ρ.im
        have hCL0 : C * logHeight q 0 ≤ 1 / (40 * η) := by
          rw [← hCL]
          exact mul_le_mul_of_nonneg_left hL0le (by positivity)
        have hσ_eq : (σ : ℂ) = (⟨σ, 0⟩ : ℂ) := by apply Complex.ext <;> simp
        by_cases hχ1 : χ = 1
        · subst hχ1
          have hpos : 0 ≤ (-logDeriv (1 : DirichletCharacter ℂ q).LFunction (⟨σ, 0⟩ : ℂ)).re := by
            have hh := quad_pair_logDeriv_nonneg (χ := (1 : DirichletCharacter ℂ q)) (by simp) hσ1
            rw [hσ_eq] at hh
            linarith
          have hp : (principalFlag (1 : DirichletCharacter ℂ q) / ((⟨σ, 0⟩ : ℂ) - 1)).re = 1 / (8 * η) := by
            simp only [principalFlag, ite_true]
            have he : (⟨σ, 0⟩ : ℂ) - 1 = ((8 * η : ℝ) : ℂ) := by apply Complex.ext <;> simp [σ]
            rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
          rw [hp] at hbχ
          have hlt0 : 1 / (8 * η) + 1 / (40 * η) - 16 / (81 * η) < 0 := by
            have he : 1 / (8 * η) + 1 / (40 * η) - 16 / (81 * η) = -(154 / (3240 * η)) := by
              field_simp; ring
            rw [he]
            have : 0 < 154 / (3240 * η) := by positivity
            linarith
          linarith
        · obtain ⟨Z0, _, hZ0⟩ := hre q 1 σ 0 hσ1 hσ2
          have hb0 := hZ0 ∅ (Finset.empty_subset _)
          simp only [Finset.sum_empty, sub_zero] at hb0
          have hp0 : (principalFlag (1 : DirichletCharacter ℂ q) / ((⟨σ, 0⟩ : ℂ) - 1)).re = 1 / (8 * η) := by
            simp only [principalFlag, ite_true]
            have he : (⟨σ, 0⟩ : ℂ) - 1 = ((8 * η : ℝ) : ℂ) := by apply Complex.ext <;> simp [σ]
            rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
          have hpχ : (principalFlag χ / ((⟨σ, 0⟩ : ℂ) - 1)).re = 0 := by
            simp [principalFlag, hχ1]
          rw [hp0] at hb0
          rw [hpχ, zero_add] at hbχ
          have hpos := quad_pair_logDeriv_nonneg hχ2 hσ1
          rw [hσ_eq] at hpos
          have hlt0 : 1 / (8 * η) + 2 * (1 / (40 * η)) - 16 / (81 * η) < 0 := by
            have he : 1 / (8 * η) + 2 * (1 / (40 * η)) - 16 / (81 * η) = -(73 / (3240 * η)) := by
              field_simp; ring
            rw [he]
            have : 0 < 73 / (3240 * η) := by positivity
            linarith
          linarith
    · exact hcase_341 (Or.inl hχ2)
  · -- Part 2: real zero in the Page strip is simple (multiplicity 1)
    intro q _ χ β hχ hχ2 hzero hβ
    have hL1 : 1 ≤ logHeight q 0 := logHeight_ge_one q 0
    have hL0 : 0 < logHeight q 0 := zero_lt_one.trans_le hL1
    have hβ1 : β ≤ 1 := by
      by_contra! hgt
      exact regularizedL_ne_zero_right χ (by simpa using hgt) hzero
    have hpos_ord : 0 < analyticOrderNatAt (regularizedL χ) (β : ℂ) :=
      (regularizedL_analyticOrderNatAt_pos_iff χ (β : ℂ)).mpr hzero
    by_contra hne1
    have hge2 : (2 : ℝ) ≤ analyticOrderNatAt (regularizedL χ) (β : ℂ) := by
      exact_mod_cast (show 2 ≤ analyticOrderNatAt (regularizedL χ) (β : ℂ) by omega)
    let L : ℝ := logHeight q 0
    let η : ℝ := 1 / (10 * C * L)
    have hη : 0 < η := by dsimp [η]; positivity
    have hη_le : η ≤ 1 / 10 := by
      dsimp [η]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hε : 1 - β ≤ η / 2 := by
      dsimp [c_P, η] at hβ ⊢
      have he : 1 / (800 * C) / L ≤ 1 / (10 * C * L) / 2 := by
        rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    let σ : ℝ := 1 + η
    have hσ1 : 1 < σ := by dsimp [σ]; linarith
    have hσ2 : σ ≤ 3 / 2 := by dsimp [σ]; linarith
    have hβ_mem : (β : ℂ) ∈ closedBall (⟨2, 0⟩ : ℂ) (33 / 20 : ℝ) := by
      rw [mem_closedBall, dist_eq_norm]
      have he : (β : ℂ) - (⟨2, 0⟩ : ℂ) = ((β - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    obtain ⟨Z0, _, hZ0⟩ := hre q 1 σ 0 hσ1 hσ2
    obtain ⟨Z1, hZ1, hZ1b⟩ := hre q χ σ 0 hσ1 hσ2
    have hb0 := hZ0 ∅ (Finset.empty_subset _)
    have hb1 := hZ1b {(β : ℂ)} (Finset.singleton_subset_iff.mpr ((hZ1 _).mpr ⟨hβ_mem, hzero⟩))
    simp only [Finset.sum_empty, sub_zero, Finset.sum_singleton] at hb0 hb1
    have hp0 : (principalFlag (1 : DirichletCharacter ℂ q) / ((⟨σ, 0⟩ : ℂ) - 1)).re = 1 / η := by
      simp only [principalFlag, ite_true]
      have he : (⟨σ, 0⟩ : ℂ) - 1 = (η : ℂ) := by apply Complex.ext <;> simp [σ]
      rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have hp1 : (principalFlag χ / ((⟨σ, 0⟩ : ℂ) - 1)).re = 0 := by simp [principalFlag, hχ]
    rw [hp0] at hb0
    rw [hp1, zero_add] at hb1
    have hterm : 4 / (3 * η) ≤
        (analyticOrderNatAt (regularizedL χ) (β : ℂ) : ℝ) *
          ((1 : ℂ) / ((⟨σ, 0⟩ : ℂ) - (β : ℂ))).re := by
      have he : (⟨σ, 0⟩ : ℂ) - (β : ℂ) = ((η + (1 - β) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [σ] <;> ring
      rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      have h1 : 2 / (3 * η) ≤ 1 / (η + (1 - β)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc
        4 / (3 * η) = 2 * (2 / (3 * η)) := by ring
        _ ≤ (analyticOrderNatAt (regularizedL χ) (β : ℂ) : ℝ) * (1 / (η + (1 - β))) :=
          mul_le_mul hge2 h1 (by positivity) (by linarith)
    have hpos := quad_pair_logDeriv_nonneg hχ2 hσ1
    have hσ_eq : (σ : ℂ) = (⟨σ, 0⟩ : ℂ) := by apply Complex.ext <;> simp
    rw [hσ_eq] at hpos
    have hCL : C * logHeight q 0 = 1 / (10 * η) := by dsimp [η, L]; field_simp
    have hcontra : 1 / η + 2 * (1 / (10 * η)) - 4 / (3 * η) < 0 := by
      have he : 1 / η + 2 * (1 / (10 * η)) - 4 / (3 * η) = -(2 / (15 * η)) := by
        field_simp; ring
      rw [he]
      have : 0 < 2 / (15 * η) := by positivity
      linarith
    have hadd2 : 2 / (3 * η) + 2 / (3 * η) = 4 / (3 * η) := by ring
    linarith
  · -- Part 3: at most one real zero of a real character in the Page strip
    intro q _ χ β₁ β₂ hχ hχ2 hz1 hz2 hne
    by_contra! hle
    have hβ1le : 1 - β₁ ≤ c_P / logHeight q 0 := (le_max_left _ _).trans hle
    have hβ2le : 1 - β₂ ≤ c_P / logHeight q 0 := (le_max_right _ _).trans hle
    have hL1 : 1 ≤ logHeight q 0 := logHeight_ge_one q 0
    have hL0 : 0 < logHeight q 0 := zero_lt_one.trans_le hL1
    have hβ1_1 : β₁ ≤ 1 := by
      by_contra! hgt; exact regularizedL_ne_zero_right χ (by simpa using hgt) hz1
    have hβ2_1 : β₂ ≤ 1 := by
      by_contra! hgt; exact regularizedL_ne_zero_right χ (by simpa using hgt) hz2
    let L : ℝ := logHeight q 0
    let η : ℝ := 1 / (10 * C * L)
    have hη : 0 < η := by dsimp [η]; positivity
    have hη_le : η ≤ 1 / 10 := by
      dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hε1 : 1 - β₁ ≤ η / 2 := by
      dsimp [c_P, η] at hβ1le ⊢
      have he : 1 / (800 * C) / L ≤ 1 / (10 * C * L) / 2 := by
        rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hε2 : 1 - β₂ ≤ η / 2 := by
      dsimp [c_P, η] at hβ2le ⊢
      have he : 1 / (800 * C) / L ≤ 1 / (10 * C * L) / 2 := by
        rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    let σ : ℝ := 1 + η
    have hσ1 : 1 < σ := by dsimp [σ]; linarith
    have hσ2 : σ ≤ 3 / 2 := by dsimp [σ]; linarith
    have hmem (β : ℝ) (h1 : β ≤ 1) (h2 : 1 - β ≤ η / 2) :
        (β : ℂ) ∈ closedBall (⟨2, 0⟩ : ℂ) (33 / 20 : ℝ) := by
      rw [mem_closedBall, dist_eq_norm]
      have he : (β : ℂ) - (⟨2, 0⟩ : ℂ) = ((β - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    obtain ⟨Z0, _, hZ0⟩ := hre q 1 σ 0 hσ1 hσ2
    obtain ⟨Z1, hZ1, hZ1b⟩ := hre q χ σ 0 hσ1 hσ2
    have hneC : (β₁ : ℂ) ≠ (β₂ : ℂ) := fun h => hne (Complex.ofReal_injective h)
    have hsub : ({(β₁ : ℂ), (β₂ : ℂ)} : Finset ℂ) ⊆ Z1 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (hZ1 _).mpr ⟨hmem β₁ hβ1_1 hε1, hz1⟩
      · rw [Finset.mem_singleton.mp hz']
        exact (hZ1 _).mpr ⟨hmem β₂ hβ2_1 hε2, hz2⟩
    have hb0 := hZ0 ∅ (Finset.empty_subset _)
    have hb1 := hZ1b {(β₁ : ℂ), (β₂ : ℂ)} hsub
    simp only [Finset.sum_empty, sub_zero] at hb0
    rw [Finset.sum_pair hneC] at hb1
    have hp0 : (principalFlag (1 : DirichletCharacter ℂ q) / ((⟨σ, 0⟩ : ℂ) - 1)).re = 1 / η := by
      simp only [principalFlag, ite_true]
      have he : (⟨σ, 0⟩ : ℂ) - 1 = (η : ℂ) := by apply Complex.ext <;> simp [σ]
      rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have hp1 : (principalFlag χ / ((⟨σ, 0⟩ : ℂ) - 1)).re = 0 := by simp [principalFlag, hχ]
    rw [hp0] at hb0
    rw [hp1, zero_add] at hb1
    have hterm (β : ℝ) (hz : regularizedL χ (β : ℂ) = 0) (hε : 1 - β ≤ η / 2) :
        2 / (3 * η) ≤ (analyticOrderNatAt (regularizedL χ) (β : ℂ) : ℝ) *
          ((1 : ℂ) / ((⟨σ, 0⟩ : ℂ) - (β : ℂ))).re := by
      have ho : (1 : ℝ) ≤ analyticOrderNatAt (regularizedL χ) (β : ℂ) := by
        exact_mod_cast (regularizedL_analyticOrderNatAt_pos_iff χ (β : ℂ)).mpr hz
      have he : (⟨σ, 0⟩ : ℂ) - (β : ℂ) = ((η + (1 - β) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [σ] <;> ring
      rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      have h0 : 0 ≤ 1 - β := by
        by_contra! h
        exact regularizedL_ne_zero_right χ (by simpa using (show 1 < β by linarith)) hz
      have h1 : 2 / (3 * η) ≤ 1 / (η + (1 - β)) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        linarith
      exact (one_mul _).symm.trans_le (mul_le_mul ho h1 (by positivity) (by linarith))
    have ht1 := hterm β₁ hz1 hε1
    have ht2 := hterm β₂ hz2 hε2
    have hpos := quad_pair_logDeriv_nonneg hχ2 hσ1
    have hσ_eq : (σ : ℂ) = (⟨σ, 0⟩ : ℂ) := by apply Complex.ext <;> simp
    rw [hσ_eq] at hpos
    have hCL : C * logHeight q 0 = 1 / (10 * η) := by dsimp [η, L]; field_simp
    have hcontra : 1 / η + 2 * (1 / (10 * η)) - 4 / (3 * η) < 0 := by
      have he : 1 / η + 2 * (1 / (10 * η)) - 4 / (3 * η) = -(2 / (15 * η)) := by
        field_simp; ring
      rw [he]
      have : 0 < 2 / (15 * η) := by positivity
      linarith
    have hadd2 : 2 / (3 * η) + 2 / (3 * η) = 4 / (3 * η) := by ring
    linarith
  · -- Part 4: Landau uniqueness across two distinct real characters
    intro q _ χ₁ χ₂ β₁ β₂ hχ1 hχ2 hprod hsq1 hsq2 hz1 hz2
    by_contra! hle
    have hβ1le : 1 - β₁ ≤ c_P / logHeight q 0 := (le_max_left _ _).trans hle
    have hβ2le : 1 - β₂ ≤ c_P / logHeight q 0 := (le_max_right _ _).trans hle
    have hL1 : 1 ≤ logHeight q 0 := logHeight_ge_one q 0
    have hL0 : 0 < logHeight q 0 := zero_lt_one.trans_le hL1
    have hβ1_1 : β₁ ≤ 1 := by
      by_contra! hgt; exact regularizedL_ne_zero_right χ₁ (by simpa using hgt) hz1
    have hβ2_1 : β₂ ≤ 1 := by
      by_contra! hgt; exact regularizedL_ne_zero_right χ₂ (by simpa using hgt) hz2
    let L : ℝ := logHeight q 0
    let η : ℝ := 1 / (20 * C * L)
    have hη : 0 < η := by dsimp [η]; positivity
    have hη_le : η ≤ 1 / 20 := by
      dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hε1 : 1 - β₁ ≤ η / 2 := by
      dsimp [c_P, η] at hβ1le ⊢
      have he : 1 / (800 * C) / L ≤ 1 / (20 * C * L) / 2 := by
        rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hε2 : 1 - β₂ ≤ η / 2 := by
      dsimp [c_P, η] at hβ2le ⊢
      have he : 1 / (800 * C) / L ≤ 1 / (20 * C * L) / 2 := by
        rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    let σ : ℝ := 1 + η
    have hσ1 : 1 < σ := by dsimp [σ]; linarith
    have hσ2 : σ ≤ 3 / 2 := by dsimp [σ]; linarith
    have hmem (β : ℝ) (h1 : β ≤ 1) (h2 : 1 - β ≤ η / 2) :
        (β : ℂ) ∈ closedBall (⟨2, 0⟩ : ℂ) (33 / 20 : ℝ) := by
      rw [mem_closedBall, dist_eq_norm]
      have he : (β : ℂ) - (⟨2, 0⟩ : ℂ) = ((β - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    obtain ⟨Z0, _, hZ0⟩ := hre q 1 σ 0 hσ1 hσ2
    obtain ⟨Z1, hZ1, hZ1b⟩ := hre q χ₁ σ 0 hσ1 hσ2
    obtain ⟨Z2, hZ2, hZ2b⟩ := hre q χ₂ σ 0 hσ1 hσ2
    obtain ⟨Z3, _, hZ3⟩ := hre q (χ₁ * χ₂) σ 0 hσ1 hσ2
    have hb0 := hZ0 ∅ (Finset.empty_subset _)
    have hb1 := hZ1b {(β₁ : ℂ)} (Finset.singleton_subset_iff.mpr ((hZ1 _).mpr ⟨hmem β₁ hβ1_1 hε1, hz1⟩))
    have hb2 := hZ2b {(β₂ : ℂ)} (Finset.singleton_subset_iff.mpr ((hZ2 _).mpr ⟨hmem β₂ hβ2_1 hε2, hz2⟩))
    have hb3 := hZ3 ∅ (Finset.empty_subset _)
    simp only [Finset.sum_empty, sub_zero, Finset.sum_singleton] at hb0 hb1 hb2 hb3
    have hp0 : (principalFlag (1 : DirichletCharacter ℂ q) / ((⟨σ, 0⟩ : ℂ) - 1)).re = 1 / η := by
      simp only [principalFlag, ite_true]
      have he : (⟨σ, 0⟩ : ℂ) - 1 = (η : ℂ) := by apply Complex.ext <;> simp [σ]
      rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have hp1 : (principalFlag χ₁ / ((⟨σ, 0⟩ : ℂ) - 1)).re = 0 := by simp [principalFlag, hχ1]
    have hp2 : (principalFlag χ₂ / ((⟨σ, 0⟩ : ℂ) - 1)).re = 0 := by simp [principalFlag, hχ2]
    have hp3 : (principalFlag (χ₁ * χ₂) / ((⟨σ, 0⟩ : ℂ) - 1)).re = 0 := by simp [principalFlag, hprod]
    rw [hp0] at hb0
    rw [hp1, zero_add] at hb1
    rw [hp2, zero_add] at hb2
    rw [hp3, zero_add] at hb3
    have hterm (χ : DirichletCharacter ℂ q) (β : ℝ) (hβ1 : β ≤ 1)
        (hz : regularizedL χ (β : ℂ) = 0) (hε : 1 - β ≤ η / 2) :
        2 / (3 * η) ≤ (analyticOrderNatAt (regularizedL χ) (β : ℂ) : ℝ) *
          ((1 : ℂ) / ((⟨σ, 0⟩ : ℂ) - (β : ℂ))).re := by
      have ho : (1 : ℝ) ≤ analyticOrderNatAt (regularizedL χ) (β : ℂ) := by
        exact_mod_cast (regularizedL_analyticOrderNatAt_pos_iff χ (β : ℂ)).mpr hz
      have he : (⟨σ, 0⟩ : ℂ) - (β : ℂ) = ((η + (1 - β) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [σ] <;> ring
      rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      have h1 : 2 / (3 * η) ≤ 1 / (η + (1 - β)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact (one_mul _).symm.trans_le (mul_le_mul ho h1 (by positivity) (by linarith))
    have ht1 := hterm χ₁ β₁ hβ1_1 hz1 hε1
    have ht2 := hterm χ₂ β₂ hβ2_1 hz2 hε2
    have hpos := quad_four_logDeriv_nonneg hsq1 hsq2 hσ1
    have hσ_eq : (σ : ℂ) = (⟨σ, 0⟩ : ℂ) := by apply Complex.ext <;> simp
    rw [hσ_eq] at hpos
    have hCL : C * logHeight q 0 = 1 / (20 * η) := by dsimp [η, L]; field_simp
    have hcontra : 1 / η + 4 * (1 / (20 * η)) - 4 / (3 * η) < 0 := by
      have he : 1 / η + 4 * (1 / (20 * η)) - 4 / (3 * η) = -(2 / (15 * η)) := by
        field_simp; ring
      rw [he]
      have : 0 < 2 / (15 * η) := by positivity
      linarith
    have hadd2 : 2 / (3 * η) + 2 / (3 * η) = 4 / (3 * η) := by ring
    linarith

lemma page_no_principal_real_zero_with_siegel :
    ∃ c_P : ℝ, 0 < c_P ∧ c_P ≤ 1 / 16 ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        regularizedL χ ρ = 0 → (χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
          c_P / logHeight q ρ.im ≤ 1 - ρ.re) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
        χ ≠ 1 → χ ^ 2 = 1 → regularizedL χ (β : ℂ) = 0 →
        1 - β ≤ c_P / logHeight q 0 →
          analyticOrderNatAt (regularizedL χ) (β : ℂ) = 1) ∧
      (∀ (q : ℕ) [NeZero q] (χ₁ χ₂ : DirichletCharacter ℂ q) (β₁ : ℝ) (ρ : ℂ),
        χ₁ ≠ 1 → χ₁ ^ 2 = 1 →
        regularizedL χ₁ (β₁ : ℂ) = 0 → 1 - β₁ ≤ c_P / logHeight q 0 →
        regularizedL χ₂ ρ = 0 → ¬(χ₂ = χ₁ ∧ ρ = (β₁ : ℂ)) →
          c_P / logHeight q ρ.im ≤ 1 - ρ.re) := by
  obtain ⟨c_P1, hcP1, hcP1_16, h1, h2, h3, h4⟩ := page_zero_free_all
  obtain ⟨C, hC, hre⟩ := regularizedL_re_logDeriv_le
  let c_P : ℝ := min c_P1 (1 / (800 * C))
  have hcP : 0 < c_P := lt_min hcP1 (by positivity)
  have hcP16 : c_P ≤ 1 / 16 := (min_le_left _ _).trans hcP1_16
  refine ⟨c_P, hcP, hcP16, ?_, ?_, ?_⟩
  · intro q _ χ ρ hz hc
    exact (div_le_div_of_nonneg_right (min_le_left _ _)
      (zero_le_one.trans (logHeight_ge_one q ρ.im))).trans (h1 q χ ρ hz hc)
  · intro q _ χ β hχ hχ2 hz hβ
    exact h2 q χ β hχ hχ2 hz (hβ.trans (div_le_div_of_nonneg_right (min_le_left _ _)
      (zero_le_one.trans (logHeight_ge_one q 0))))
  · intro q _ χ₁ χ₂ β₁ ρ hχ1 hsq1 hz1 hβ1 hz2 hne
    by_cases hcase : χ₂ ^ 2 ≠ 1 ∨ ρ.im ≠ 0
    · exact (div_le_div_of_nonneg_right (min_le_left _ _)
        (zero_le_one.trans (logHeight_ge_one q ρ.im))).trans (h1 q χ₂ ρ hz2 hcase)
    · push Not at hcase
      rcases hcase with ⟨hsq2, him0⟩
      have hρeq : ρ = (ρ.re : ℂ) := by apply Complex.ext <;> simp [him0]
      rw [him0]
      rw [hρeq] at hz2 hne
      have hβ1' : 1 - β₁ ≤ c_P1 / logHeight q 0 :=
        hβ1.trans (div_le_div_of_nonneg_right (min_le_left _ _)
          (zero_le_one.trans (logHeight_ge_one q 0)))
      by_cases h2eq1 : χ₂ = 1
      · subst h2eq1
        by_contra! hlt
        have hL1 : 1 ≤ logHeight q 0 := logHeight_ge_one q 0
        have hL0 : 0 < logHeight q 0 := zero_lt_one.trans_le hL1
        have hβ1_1 : β₁ ≤ 1 := by
          by_contra! hgt; exact regularizedL_ne_zero_right χ₁ (by simpa using hgt) hz1
        have hρ_1 : ρ.re ≤ 1 := by
          by_contra! hgt
          exact regularizedL_ne_zero_right (1 : DirichletCharacter ℂ q) (by simpa using hgt) hz2
        let L : ℝ := logHeight q 0
        let η : ℝ := 1 / (10 * C * L)
        have hη : 0 < η := by dsimp [η]; positivity
        have hη_le : η ≤ 1 / 10 := by
          dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hcP_le : c_P / L ≤ η / 2 := by
          have h1' : c_P ≤ 1 / (800 * C) := min_le_right _ _
          have h2' : c_P / L ≤ (1 / (800 * C)) / L := div_le_div_of_nonneg_right h1' hL0.le
          have h3' : (1 / (800 * C)) / L ≤ η / 2 := by
            dsimp [η]; rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          exact h2'.trans h3'
        have hε1 : 1 - β₁ ≤ η / 2 := hβ1.trans hcP_le
        have hε2 : 1 - ρ.re ≤ η / 2 := hlt.le.trans hcP_le
        let σ : ℝ := 1 + η
        have hσ1 : 1 < σ := by dsimp [σ]; linarith
        have hσ2 : σ ≤ 3 / 2 := by dsimp [σ]; linarith
        have hmem (β : ℝ) (h1' : β ≤ 1) (h2' : 1 - β ≤ η / 2) :
            (β : ℂ) ∈ closedBall (⟨2, 0⟩ : ℂ) (33 / 20 : ℝ) := by
          rw [mem_closedBall, dist_eq_norm]
          have he : (β : ℂ) - (⟨2, 0⟩ : ℂ) = ((β - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp
          rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          linarith
        obtain ⟨Z0, hZ0, hZ0b⟩ := hre q 1 σ 0 hσ1 hσ2
        obtain ⟨Z1, hZ1, hZ1b⟩ := hre q χ₁ σ 0 hσ1 hσ2
        have hb0 := hZ0b {(ρ.re : ℂ)} (Finset.singleton_subset_iff.mpr ((hZ0 _).mpr ⟨hmem ρ.re hρ_1 hε2, hz2⟩))
        have hb1 := hZ1b {(β₁ : ℂ)} (Finset.singleton_subset_iff.mpr ((hZ1 _).mpr ⟨hmem β₁ hβ1_1 hε1, hz1⟩))
        simp only [Finset.sum_singleton] at hb0 hb1
        have hp0 : (principalFlag (1 : DirichletCharacter ℂ q) / ((⟨σ, 0⟩ : ℂ) - 1)).re = 1 / η := by
          simp only [principalFlag, ite_true]
          have he : (⟨σ, 0⟩ : ℂ) - 1 = (η : ℂ) := by apply Complex.ext <;> simp [σ]
          rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
        have hp1 : (principalFlag χ₁ / ((⟨σ, 0⟩ : ℂ) - 1)).re = 0 := by simp [principalFlag, hχ1]
        rw [hp0] at hb0
        rw [hp1, zero_add] at hb1
        have hterm (χ : DirichletCharacter ℂ q) (β : ℝ) (hβ1' : β ≤ 1)
            (hz : regularizedL χ (β : ℂ) = 0) (hε : 1 - β ≤ η / 2) :
            2 / (3 * η) ≤ (analyticOrderNatAt (regularizedL χ) (β : ℂ) : ℝ) *
              ((1 : ℂ) / ((⟨σ, 0⟩ : ℂ) - (β : ℂ))).re := by
          have ho : (1 : ℝ) ≤ analyticOrderNatAt (regularizedL χ) (β : ℂ) := by
            exact_mod_cast (regularizedL_analyticOrderNatAt_pos_iff χ (β : ℂ)).mpr hz
          have he : (⟨σ, 0⟩ : ℂ) - (β : ℂ) = ((η + (1 - β) : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [σ] <;> ring
          rw [he, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
          have h1' : 2 / (3 * η) ≤ 1 / (η + (1 - β)) := by
            rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
          exact (one_mul _).symm.trans_le (mul_le_mul ho h1' (by positivity) (by linarith))
        have ht0 := hterm 1 ρ.re hρ_1 hz2 hε2
        have ht1 := hterm χ₁ β₁ hβ1_1 hz1 hε1
        have hpos := quad_pair_logDeriv_nonneg hsq1 hσ1
        have hσ_eq : (σ : ℂ) = (⟨σ, 0⟩ : ℂ) := by apply Complex.ext <;> simp
        rw [hσ_eq] at hpos
        have hCL : C * logHeight q 0 = 1 / (10 * η) := by dsimp [η, L]; field_simp
        have hcontra : 1 / η + 2 * (1 / (10 * η)) - 4 / (3 * η) < 0 := by
          have he : 1 / η + 2 * (1 / (10 * η)) - 4 / (3 * η) = -(2 / (15 * η)) := by
            field_simp; ring
          rw [he]
          have : 0 < 2 / (15 * η) := by positivity
          linarith
        have hadd2 : 2 / (3 * η) + 2 / (3 * η) = 4 / (3 * η) := by ring
        linarith
      · by_cases h2eqχ1 : χ₂ = χ₁
        · subst χ₂
          have hneR : β₁ ≠ ρ.re := fun he => hne ⟨rfl, by simp [he]⟩
          have hmax := h3 q χ₁ β₁ ρ.re hχ1 hsq1 hz1 hz2 hneR
          have hmax' : c_P / logHeight q 0 < max (1 - β₁) (1 - ρ.re) :=
            (div_le_div_of_nonneg_right (min_le_left _ _)
              (zero_le_one.trans (logHeight_ge_one q 0))).trans_lt hmax
          rcases le_total (1 - β₁) (1 - ρ.re) with hle | hle
          · rw [max_eq_right hle] at hmax'; exact hmax'.le
          · rw [max_eq_left hle] at hmax'; linarith
        · have hprod : χ₁ * χ₂ ≠ 1 := by
            intro hp
            have hinv : χ₁ = χ₂ := by
              calc
                χ₁ = χ₁ * (χ₂ * χ₂) := by rw [← pow_two, hsq2, mul_one]
                _ = (χ₁ * χ₂) * χ₂ := by rw [mul_assoc]
                _ = χ₂ := by rw [hp, one_mul]
            exact h2eqχ1 hinv.symm
          have hmax := h4 q χ₁ χ₂ β₁ ρ.re hχ1 h2eq1 hprod hsq1 hsq2 hz1 hz2
          have hmax' : c_P / logHeight q 0 < max (1 - β₁) (1 - ρ.re) :=
            (div_le_div_of_nonneg_right (min_le_left _ _)
              (zero_le_one.trans (logHeight_ge_one q 0))).trans_lt hmax
          rcases le_total (1 - β₁) (1 - ρ.re) with hle | hle
          · rw [max_eq_right hle] at hmax'; exact hmax'.le
          · rw [max_eq_left hle] at hmax'; linarith

/-! ### Part 2D: Poisson-Tail Autocorrelation Kernel and Deuring-Heilbronn Zero Repulsion -/

lemma sum_pow_div_factorial_le_exp (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ k ∈ Finset.range m, x ^ k / (k.factorial : ℝ)) ≤ Real.exp x := by
  induction m generalizing x with
  | zero => simp [(Real.exp_pos x).le]
  | succ m ih =>
    have hdiff : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun y => Real.exp y - ∑ k ∈ Finset.range (m + 1), y ^ k / (k.factorial : ℝ))
          (Real.exp t - ∑ k ∈ Finset.range m, t ^ k / (k.factorial : ℝ)) t := by
      intro t _
      have h1 := Real.hasDerivAt_exp t
      have h2 : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range (m + 1), y ^ k / (k.factorial : ℝ))
          (∑ k ∈ Finset.range m, t ^ k / (k.factorial : ℝ)) t := by
        have hsum : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range (m + 1), y ^ k / (k.factorial : ℝ))
            (∑ k ∈ Finset.range (m + 1), ((k : ℝ) * t ^ (k - 1)) / (k.factorial : ℝ)) t := by
          apply HasDerivAt.fun_sum
          intro k _
          cases k with
          | zero =>
            simpa using hasDerivAt_const t (1 : ℝ)
          | succ k =>
            have hp := (hasDerivAt_pow (k + 1) t).div_const (((k + 1).factorial : ℝ))
            simpa [Nat.cast_add, Nat.cast_one] using hp
        convert hsum using 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        apply Finset.sum_congr rfl
        intro k _
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      exact h1.sub h2
    have hmono : MonotoneOn
        (fun y => Real.exp y - ∑ k ∈ Finset.range (m + 1), y ^ k / (k.factorial : ℝ))
        (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by fun_prop : Continuous fun y : ℝ =>
          Real.exp y - ∑ k ∈ Finset.range (m + 1), y ^ k / (k.factorial : ℝ)).continuousOn
      · exact fun t ht => (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hdiff t ht0).deriv]
        exact sub_nonneg.mpr (ih ht0)
    have h0 : (0 : ℝ) ≤ Real.exp 0 - ∑ k ∈ Finset.range (m + 1), (0 : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp
    have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    linarith

lemma integrableOn_pow_mul_exp_neg_Ioi_real (n : ℕ) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-r * t)) (Ioi 0) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := r)
    (by linarith) (by norm_num) hr
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [Real.rpow_one, Real.rpow_natCast, neg_mul]

lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ n * Complex.exp (-w * (t : ℂ))) (Ioi 0) := by
  have hreal := integrableOn_pow_mul_exp_neg_Ioi_real n hw
  refine hreal.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.pow n).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0,
      Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact le_rfl

lemma tendsto_pow_mul_exp_neg_atTop (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ n * Complex.exp (-w * (t : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun t : ℝ => (w.re * t) ^ n * Real.exp (-(w.re * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (Filter.Tendsto.const_mul_atTop hw tendsto_id)
  have h2 : Tendsto (fun t : ℝ => t ^ n * Real.exp (-w.re * t)) atTop (𝓝 0) := by
    have hmul := h1.const_mul ((w.re ^ n)⁻¹)
    simp only [mul_zero] at hmul
    refine hmul.congr fun t => ?_
    rw [mul_pow, neg_mul]
    have hne : w.re ^ n ≠ 0 := pow_ne_zero n hw.ne'
    field_simp [hne]
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
    Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, neg_mul]

lemma integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ n * Complex.exp (-w * (t : ℂ))) =
      (n.factorial : ℂ) / w ^ (n + 1) := by
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl _ hw
  have hexp_deriv (t : ℝ) :
      HasDerivAt (fun x : ℝ => Complex.exp (-w * (x : ℂ)))
        ((-w) * Complex.exp (-w * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun z : ℂ => (-w) * z) (-w) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul (-w)
    have hcomp := ((Complex.hasDerivAt_exp (-w * (t : ℂ))).comp (t : ℂ) hlin).comp_ofReal
    simpa [Function.comp_def, mul_comm] using hcomp
  induction n with
  | zero =>
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -Complex.exp (-w * (x : ℂ)) / w)
          ((t : ℂ) ^ 0 * Complex.exp (-w * (t : ℂ))) t := by
      intro t _
      have hnd := ((hexp_deriv t).neg).div_const w
      convert hnd using 1
      field_simp [hw0]
    have htend : Tendsto (fun x : ℝ => -Complex.exp (-w * (x : ℂ)) / w) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_mul_exp_neg_atTop 0 hw).neg.div_const w
      simpa using h0
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      hderiv (integrableOn_pow_mul_exp_neg_Ioi 0 hw) htend
    rw [hint]
    simp [div_eq_mul_inv]
  | succ n ih =>
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ (n + 1) * Complex.exp (-w * (x : ℂ)))
          ((((n + 1 : ℕ) : ℂ) * ((t : ℂ) ^ n * Complex.exp (-w * (t : ℂ)))) -
            w * ((t : ℂ) ^ (n + 1) * Complex.exp (-w * (t : ℂ)))) t := by
      intro t _
      have hp : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n) t := by
        have h1 := (hasDerivAt_pow (n + 1) (t : ℂ)).comp_ofReal
        simpa using h1
      convert hp.mul (hexp_deriv t) using 1
      ring
    have hint1 := (integrableOn_pow_mul_exp_neg_Ioi n hw).const_mul ((n + 1 : ℕ) : ℂ)
    have hint2 := (integrableOn_pow_mul_exp_neg_Ioi (n + 1) hw).const_mul w
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      hderiv (hint1.sub hint2) (tendsto_pow_mul_exp_neg_atTop (n + 1) hw)
    rw [MeasureTheory.integral_sub hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ih] at hftc
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero] at hftc
    have heq : w * (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (n + 1) * Complex.exp (-w * (t : ℂ))) =
        ((n + 1 : ℕ) : ℂ) * ((n.factorial : ℂ) / w ^ (n + 1)) := by
      linear_combination -hftc
    have hres : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (n + 1) * Complex.exp (-w * (t : ℂ))) =
        (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ)) / w ^ (n + 2) := by
      apply mul_left_cancel₀ hw0
      rw [heq, pow_succ]
      field_simp [hw0]
      ring
    rw [hres, Nat.factorial_succ, Nat.cast_mul]

lemma integral_pow_mul_exp_neg_mul_Ioi_real (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, t ^ n * Real.exp (-r * t)) = (n.factorial : ℝ) / r ^ (n + 1) := by
  have hc := integral_pow_mul_exp_neg_mul_Ioi n (w := (r : ℂ)) (by simpa using hr)
  have hre := congrArg Complex.re hc
  have hcomm := Complex.reCLM.integral_comp_comm
    (integrableOn_pow_mul_exp_neg_Ioi n (w := (r : ℂ)) (by simpa using hr))
  have heq : (∫ t : ℝ in Ioi 0, Complex.reCLM ((t : ℂ) ^ n * Complex.exp (-(r : ℂ) * (t : ℂ)))) =
      ∫ t : ℝ in Ioi 0, t ^ n * Real.exp (-r * t) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t _
    have hcast : (t : ℂ) ^ n * Complex.exp (-(r : ℂ) * (t : ℂ)) =
        ((t ^ n * Real.exp (-r * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
      push_cast; ring
    change ((t : ℂ) ^ n * Complex.exp (-(r : ℂ) * (t : ℂ))).re = _
    rw [hcast, Complex.ofReal_re]
  rw [← heq, hcomm]
  change (∫ t : ℝ in Ioi 0, (t : ℂ) ^ n * Complex.exp (-(r : ℂ) * (t : ℂ))).re = _
  rw [hre, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

/-- The Poisson-tail profile `g_m(t) = e^{-2 t} ∑_{k=0}^m (2 t)^k / k!`. -/
noncomputable def poissonG (m : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-2 * t) * ∑ k ∈ Finset.range (m + 1), (2 * t) ^ k / (k.factorial : ℝ)

/-- Positive autocorrelation Taylor coefficients of `g_m`. -/
noncomputable def poissonCoeff (m j : ℕ) : ℝ :=
  ((2 : ℝ) ^ j / 4) * ∑ a ∈ Finset.range (m + 1 - j), ∑ l ∈ Finset.range (m + 1),
    (Nat.choose (a + l) a : ℝ) * (2 : ℝ) ^ (-(a + l : ℤ))

/-- One-sided autocorrelation weight `W_m(u) = e^{-2 u} ∑_{j=0}^m c_j u^j / j!`. -/
noncomputable def poissonWeight (m : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-2 * u) * ∑ j ∈ Finset.range (m + 1), poissonCoeff m j * u ^ j / (j.factorial : ℝ)

/-- Laplace transform `F_m(z) = ∑_{j=0}^m c_j / (2 + z)^{j+1}`. -/
noncomputable def poissonTransform (m : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), (poissonCoeff m j : ℂ) / ((2 : ℂ) + z) ^ (j + 1)

/-- Auxiliary exponential-polynomial primitive `h_z(t)` satisfying `h_z' = z h_z - g_m`. -/
noncomputable def poissonH (m : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((-2 : ℂ) * (t : ℂ)) * ∑ k ∈ Finset.range (m + 1),
    (2 : ℂ) ^ k * ∑ j ∈ Finset.range (k + 1),
      (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / ((2 : ℂ) + z) ^ (j + 1)

lemma poissonG_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ poissonG m t := by
  unfold poissonG
  apply mul_nonneg (Real.exp_pos _).le
  exact Finset.sum_nonneg (fun k _ => by positivity)

lemma poissonG_le_one (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : poissonG m t ≤ 1 := by
  unfold poissonG
  have hle := sum_pow_div_factorial_le_exp (m + 1) (show 0 ≤ 2 * t by linarith)
  calc
    Real.exp (-2 * t) * ∑ k ∈ Finset.range (m + 1), (2 * t) ^ k / (k.factorial : ℝ)
        ≤ Real.exp (-2 * t) * Real.exp (2 * t) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

lemma poissonCoeff_nonneg (m j : ℕ) : 0 ≤ poissonCoeff m j := by
  unfold poissonCoeff
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun l _ => by positivity))

lemma poissonCoeff_le (m j : ℕ) : poissonCoeff m j ≤ (2 : ℝ) ^ j * poissonCoeff m 0 := by
  unfold poissonCoeff
  have hsub : Finset.range (m + 1 - j) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (Nat.sub_le _ _)
  have hsum : (∑ a ∈ Finset.range (m + 1 - j), ∑ l ∈ Finset.range (m + 1),
      (Nat.choose (a + l) a : ℝ) * (2 : ℝ) ^ (-(a + l : ℤ))) ≤
      ∑ a ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
        (Nat.choose (a + l) a : ℝ) * (2 : ℝ) ^ (-(a + l : ℤ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a _ _ => Finset.sum_nonneg (fun l _ => by positivity))
  simp only [Nat.sub_zero, pow_zero]
  have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ (2 : ℝ) ^ j / 4 by positivity)
  convert hmul using 1
  ring

lemma poissonWeight_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ poissonWeight m u := by
  unfold poissonWeight
  apply mul_nonneg (Real.exp_pos _).le
  exact Finset.sum_nonneg (fun j _ => div_nonneg
    (mul_nonneg (poissonCoeff_nonneg m j) (pow_nonneg hu j)) (by positivity))

lemma integral_poissonG_eq (m : ℕ) :
    (∫ t : ℝ in Ioi 0, poissonG m t) = ((m + 1 : ℕ) : ℝ) / 2 := by
  have hrew : (fun t : ℝ => poissonG m t) =
      fun t => ∑ k ∈ Finset.range (m + 1), ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (t ^ k * Real.exp (-2 * t)) := by
    funext t
    unfold poissonG
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow]
    ring
  rw [hrew, MeasureTheory.integral_finsetSum]
  · calc
      ∑ k ∈ Finset.range (m + 1),
          ∫ t : ℝ in Ioi 0, ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (t ^ k * Real.exp (-2 * t))
          = ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_real k (by norm_num)]
            have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
            rw [pow_succ]
            field_simp [hfac]
      _ = ((m + 1 : ℕ) : ℝ) / 2 := by simp [div_eq_mul_inv]
  · intro k _
    exact (integrableOn_pow_mul_exp_neg_Ioi_real k (r := 2) (by norm_num)).const_mul _

lemma poissonCoeff_zero_eq_integral (m : ℕ) :
    poissonCoeff m 0 = ∫ t : ℝ in Ioi 0, (poissonG m t) ^ 2 := by
  have hrew : (fun t : ℝ => (poissonG m t) ^ 2) =
      fun t => ∑ a ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
        ((2 : ℝ) ^ (a + l) / ((a.factorial : ℝ) * (l.factorial : ℝ))) *
          (t ^ (a + l) * Real.exp (-4 * t)) := by
    funext t
    unfold poissonG
    rw [pow_two]
    have hexp : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-4 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show (Real.exp (-2 * t) * ∑ k ∈ Finset.range (m + 1), (2 * t) ^ k / (k.factorial : ℝ)) *
        (Real.exp (-2 * t) * ∑ k ∈ Finset.range (m + 1), (2 * t) ^ k / (k.factorial : ℝ)) =
        Real.exp (-4 * t) * ((∑ a ∈ Finset.range (m + 1), (2 * t) ^ a / (a.factorial : ℝ)) *
          (∑ l ∈ Finset.range (m + 1), (2 * t) ^ l / (l.factorial : ℝ))) by
          rw [← hexp]; ring]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_pow, mul_pow, pow_add, pow_add]
    ring
  have hint (a l : ℕ) :
      MeasureTheory.IntegrableOn (fun t : ℝ =>
        ((2 : ℝ) ^ (a + l) / ((a.factorial : ℝ) * (l.factorial : ℝ))) *
          (t ^ (a + l) * Real.exp (-4 * t))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi_real (a + l) (r := 4) (by norm_num)).const_mul _
  rw [hrew, MeasureTheory.integral_finsetSum _ (fun a _ =>
    MeasureTheory.integrable_finsetSum _ (fun l _ => hint a l))]
  unfold poissonCoeff
  simp only [Nat.sub_zero, pow_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MeasureTheory.integral_finsetSum _ (fun l _ => hint a l), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_real (a + l) (by norm_num)]
  have hch : (Nat.choose (a + l) a : ℝ) * ((a.factorial : ℝ) * (l.factorial : ℝ)) =
      ((a + l).factorial : ℝ) := by
    have h : (a + l).choose a * (a.factorial * l.factorial) = (a + l).factorial := by
      rw [Nat.choose_symm_add, ← mul_assoc]
      exact Nat.add_choose_mul_factorial_mul_factorial a l
    exact_mod_cast h
  have hpow4 : (4 : ℝ) ^ (a + l + 1) = 4 * (2 : ℝ) ^ (a + l) * (2 : ℝ) ^ (a + l) := by
    rw [pow_succ', show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    ring
  rw [show -((a : ℤ) + (l : ℤ)) = -((a + l : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, hpow4, ← hch]
  have hfa : (a.factorial : ℝ) ≠ 0 := by positivity
  have hfl : (l.factorial : ℝ) ≠ 0 := by positivity
  have h2p : (2 : ℝ) ^ (a + l) ≠ 0 := by positivity
  field_simp [hfa, hfl, h2p]

lemma poissonCoeff_zero_le (m : ℕ) : poissonCoeff m 0 ≤ ((m + 1 : ℕ) : ℝ) / 2 := by
  rw [poissonCoeff_zero_eq_integral, ← integral_poissonG_eq m]
  have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => (poissonG m t) ^ 2) (Ioi 0) := by
    have hrew : (fun t : ℝ => (poissonG m t) ^ 2) =
        fun t => ∑ a ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
          ((2 : ℝ) ^ (a + l) / ((a.factorial : ℝ) * (l.factorial : ℝ))) *
            (t ^ (a + l) * Real.exp (-4 * t)) := by
      funext t; unfold poissonG; rw [pow_two]
      have hexp : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-4 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [show (Real.exp (-2 * t) * ∑ k ∈ Finset.range (m + 1), (2 * t) ^ k / (k.factorial : ℝ)) *
          (Real.exp (-2 * t) * ∑ k ∈ Finset.range (m + 1), (2 * t) ^ k / (k.factorial : ℝ)) =
          Real.exp (-4 * t) * ((∑ a ∈ Finset.range (m + 1), (2 * t) ^ a / (a.factorial : ℝ)) *
            (∑ l ∈ Finset.range (m + 1), (2 * t) ^ l / (l.factorial : ℝ))) by rw [← hexp]; ring]
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    rw [hrew]
    refine MeasureTheory.integrable_finsetSum _ (fun a _ =>
      MeasureTheory.integrable_finsetSum _ (fun l _ =>
        (integrableOn_pow_mul_exp_neg_Ioi_real (a + l) (r := 4) (by norm_num)).const_mul _))
  have h2 : MeasureTheory.IntegrableOn (poissonG m) (Ioi 0) := by
    have hrew : poissonG m =
        fun t => ∑ k ∈ Finset.range (m + 1),
          ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (t ^ k * Real.exp (-2 * t)) := by
      funext t; unfold poissonG; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; rw [mul_pow]; ring
    rw [hrew]
    exact MeasureTheory.integrable_finsetSum _ (fun k _ =>
      (integrableOn_pow_mul_exp_neg_Ioi_real k (r := 2) (by norm_num)).const_mul _)
  refine MeasureTheory.setIntegral_mono_on h1 h2 measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [pow_two]
  exact mul_le_of_le_one_left (poissonG_nonneg m ht0) (poissonG_le_one m ht0)

lemma poissonTransform_eq_integral (m : ℕ) {z : ℂ} (hz : -2 < z.re) :
    poissonTransform m z =
      ∫ u : ℝ in Ioi 0, (poissonWeight m u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
  have hw : 0 < ((2 : ℂ) + z).re := by simp; linarith
  have hrew : (fun u : ℝ => (poissonWeight m u : ℂ) * Complex.exp (-z * (u : ℂ))) =
      fun u : ℝ => ∑ j ∈ Finset.range (m + 1),
        ((poissonCoeff m j : ℂ) / (j.factorial : ℂ)) *
          ((u : ℂ) ^ j * Complex.exp (-((2 : ℂ) + z) * (u : ℂ))) := by
    funext u
    unfold poissonWeight
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hexp : Complex.exp (-2 * (u : ℂ)) * Complex.exp (-z * (u : ℂ)) =
        Complex.exp (-((2 : ℂ) + z) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [show Complex.exp (-2 * (u : ℂ)) *
        ((poissonCoeff m j : ℂ) * (u : ℂ) ^ j / (j.factorial : ℂ)) * Complex.exp (-z * (u : ℂ)) =
        ((poissonCoeff m j : ℂ) / (j.factorial : ℂ)) * ((u : ℂ) ^ j *
          (Complex.exp (-2 * (u : ℂ)) * Complex.exp (-z * (u : ℂ)))) by ring, hexp]
  rw [hrew, MeasureTheory.integral_finsetSum _ (fun j _ =>
    (integrableOn_pow_mul_exp_neg_Ioi j hw).const_mul _)]
  unfold poissonTransform
  apply Finset.sum_congr rfl
  intro j _
  rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi j hw]
  have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hfac]

lemma poissonTransform_defect_le (m : ℕ) {z : ℂ} (hz : z.re = -1) {d : ℝ} (hd : 0 ≤ d) :
    (poissonTransform m z - poissonTransform m (z + (d : ℂ))).re ≤
      d * (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ m) := by
  have hz1 : -2 < z.re := by linarith
  have hz2 : -2 < (z + (d : ℂ)).re := by simp [hz]; linarith
  have hw1 : 0 < ((2 : ℂ) + z).re := by simp [hz]
  have hw2 : 0 < ((2 : ℂ) + (z + (d : ℂ))).re := by simp [hz]; linarith
  rw [poissonTransform_eq_integral m hz1, poissonTransform_eq_integral m hz2]
  have hint (w : ℂ) (hw : 0 < ((2 : ℂ) + w).re) :
      MeasureTheory.IntegrableOn (fun u : ℝ => (poissonWeight m u : ℂ) * Complex.exp (-w * (u : ℂ))) (Ioi 0) := by
    have hrew : (fun u : ℝ => (poissonWeight m u : ℂ) * Complex.exp (-w * (u : ℂ))) =
        fun u : ℝ => ∑ j ∈ Finset.range (m + 1),
          ((poissonCoeff m j : ℂ) / (j.factorial : ℂ)) *
            ((u : ℂ) ^ j * Complex.exp (-((2 : ℂ) + w) * (u : ℂ))) := by
      funext u; unfold poissonWeight; push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      have hexp : Complex.exp (-2 * (u : ℂ)) * Complex.exp (-w * (u : ℂ)) =
          Complex.exp (-((2 : ℂ) + w) * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [show Complex.exp (-2 * (u : ℂ)) *
          ((poissonCoeff m j : ℂ) * (u : ℂ) ^ j / (j.factorial : ℂ)) * Complex.exp (-w * (u : ℂ)) =
          ((poissonCoeff m j : ℂ) / (j.factorial : ℂ)) * ((u : ℂ) ^ j *
            (Complex.exp (-2 * (u : ℂ)) * Complex.exp (-w * (u : ℂ)))) by ring, hexp]
    rw [hrew]
    exact MeasureTheory.integrable_finsetSum _ (fun j _ =>
      (integrableOn_pow_mul_exp_neg_Ioi j hw).const_mul _)
  have hI1 := hint z hw1
  have hI2 := hint (z + (d : ℂ)) hw2
  rw [← MeasureTheory.integral_sub hI1 hI2]
  have hrhs_int : MeasureTheory.IntegrableOn
      (fun u : ℝ => d * (u * poissonWeight m u * Real.exp u)) (Ioi 0) := by
    have hrew : (fun u : ℝ => u * poissonWeight m u * Real.exp u) =
        fun u => ∑ j ∈ Finset.range (m + 1),
          (poissonCoeff m j / (j.factorial : ℝ)) * (u ^ (j + 1) * Real.exp (-1 * u)) := by
      funext u; unfold poissonWeight
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      have hexp : Real.exp (-2 * u) * Real.exp u = Real.exp (-1 * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [pow_succ]
      linear_combination (poissonCoeff m j * u ^ j * u / (j.factorial : ℝ)) * hexp
    rw [show (fun u : ℝ => d * (u * poissonWeight m u * Real.exp u)) =
        fun u => d * ∑ j ∈ Finset.range (m + 1),
          (poissonCoeff m j / (j.factorial : ℝ)) * (u ^ (j + 1) * Real.exp (-1 * u)) by
          funext u; rw [congrFun hrew u]]
    exact (MeasureTheory.integrable_finsetSum _ fun j _ =>
      (integrableOn_pow_mul_exp_neg_Ioi_real (j + 1) (r := 1) (by norm_num)).const_mul _).const_mul d
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      ‖(poissonWeight m u : ℂ) * Complex.exp (-z * (u : ℂ)) -
        (poissonWeight m u : ℂ) * Complex.exp (-(z + (d : ℂ)) * (u : ℂ))‖ ≤
        d * (u * poissonWeight m u * Real.exp u) := by
    intro u hu
    have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
    have hfac : (poissonWeight m u : ℂ) * Complex.exp (-z * (u : ℂ)) -
        (poissonWeight m u : ℂ) * Complex.exp (-(z + (d : ℂ)) * (u : ℂ)) =
        ((poissonWeight m u : ℂ) * Complex.exp (-z * (u : ℂ))) *
          ((1 - Real.exp (-d * u) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
      rw [show -(z + (d : ℂ)) * (u : ℂ) = -z * (u : ℂ) + ((-d * u : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add]
      ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (poissonWeight_nonneg m hu0),
      Complex.norm_exp,
      show (-z * (u : ℂ)).re = u by simp [Complex.mul_re, hz]]
    have h1 : 0 ≤ 1 - Real.exp (-d * u) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have h2 : 1 - Real.exp (-d * u) ≤ d * u := by
      have := Real.add_one_le_exp (-d * u)
      linarith
    rw [abs_of_nonneg h1]
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg (poissonWeight_nonneg m hu0) (Real.exp_pos u).le)
    exact h3.trans_eq (by ring)
  have hmom : (∫ u : ℝ in Ioi 0, u * poissonWeight m u * Real.exp u) ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ m := by
    have hrew : (fun u : ℝ => u * poissonWeight m u * Real.exp u) =
        fun u => ∑ j ∈ Finset.range (m + 1),
          (poissonCoeff m j / (j.factorial : ℝ)) * (u ^ (j + 1) * Real.exp (-1 * u)) := by
      funext u; unfold poissonWeight
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      have hexp : Real.exp (-2 * u) * Real.exp u = Real.exp (-1 * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [pow_succ]
      linear_combination (poissonCoeff m j * u ^ j * u / (j.factorial : ℝ)) * hexp
    rw [hrew, MeasureTheory.integral_finsetSum]
    · calc
        ∑ j ∈ Finset.range (m + 1),
            ∫ u : ℝ in Ioi 0, (poissonCoeff m j / (j.factorial : ℝ)) *
              (u ^ (j + 1) * Real.exp (-1 * u))
            = ∑ j ∈ Finset.range (m + 1), poissonCoeff m j * ((j + 1 : ℕ) : ℝ) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [MeasureTheory.integral_const_mul,
                integral_pow_mul_exp_neg_mul_Ioi_real (j + 1) (by norm_num)]
              rw [Nat.factorial_succ, Nat.cast_mul, one_pow, div_one]
              have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
              field_simp [hfac]
        _ ≤ ∑ j ∈ Finset.range (m + 1),
              ((2 : ℝ) ^ j * (((m + 1 : ℕ) : ℝ) / 2)) * ((m + 1 : ℕ) : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              have hjm : j + 1 ≤ m + 1 := by have := Finset.mem_range.mp hj; omega
              exact mul_le_mul
                ((poissonCoeff_le m j).trans (mul_le_mul_of_nonneg_left (poissonCoeff_zero_le m) (by positivity)))
                (by exact_mod_cast hjm) (by positivity) (by positivity)
        _ = ((((m + 1 : ℕ) : ℝ) ^ 2) / 2) * ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _; ring
        _ ≤ (((m + 1 : ℕ) : ℝ) ^ 2 / 2) * (2 * (2 : ℝ) ^ m) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hgeom : ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (m + 1) - 1 := by
                have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (m + 1)
                linarith
              rw [hgeom, pow_succ']
              linarith
        _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ m := by ring
    · intro j _
      exact (integrableOn_pow_mul_exp_neg_Ioi_real (j + 1) (r := 1) (by norm_num)).const_mul _
  calc
    (∫ u : ℝ in Ioi 0,
        (poissonWeight m u : ℂ) * Complex.exp (-z * (u : ℂ)) -
        (poissonWeight m u : ℂ) * Complex.exp (-(z + (d : ℂ)) * (u : ℂ))).re
        ≤ ‖∫ u : ℝ in Ioi 0,
            (poissonWeight m u : ℂ) * Complex.exp (-z * (u : ℂ)) -
            (poissonWeight m u : ℂ) * Complex.exp (-(z + (d : ℂ)) * (u : ℂ))‖ := Complex.re_le_norm _
    _ ≤ ∫ u : ℝ in Ioi 0,
          ‖(poissonWeight m u : ℂ) * Complex.exp (-z * (u : ℂ)) -
            (poissonWeight m u : ℂ) * Complex.exp (-(z + (d : ℂ)) * (u : ℂ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ in Ioi 0, d * (u * poissonWeight m u * Real.exp u) :=
          MeasureTheory.setIntegral_mono_on (hI1.sub hI2).norm hrhs_int measurableSet_Ioi hpt
    _ = d * ∫ u : ℝ in Ioi 0, u * poissonWeight m u * Real.exp u :=
          MeasureTheory.integral_const_mul _ _
    _ ≤ d * (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hmom hd

set_option maxHeartbeats 1500000 in
lemma hasDerivAt_poissonH (m : ℕ) {z : ℂ} (hz : 0 ≤ z.re) (t : ℝ) :
    HasDerivAt (poissonH m z) (z * poissonH m z t - (poissonG m t : ℂ)) t := by
  let w : ℂ := (2 : ℂ) + z
  have hw0 : w ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [w] at this; linarith
  have hS (k : ℕ) :
      HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (k + 1),
          (x : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1))
        (w * (∑ j ∈ Finset.range (k + 1),
          (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1)) -
          (t : ℂ) ^ k / (k.factorial : ℂ)) t := by
    have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (k + 1),
          (x : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1))
        (∑ j ∈ Finset.range (k + 1),
          if j = k then (0 : ℂ) else (t : ℂ) ^ (k - 1 - j) / ((k - 1 - j).factorial : ℂ) / w ^ (j + 1)) t := by
      apply HasDerivAt.fun_sum
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases heq : j = k
      · subst heq
        simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, ite_true]
        exact hasDerivAt_const t _
      · rw [if_neg heq]
        have hpos : 1 ≤ k - j := by omega
        have hkj : k - j = (k - 1 - j) + 1 := by omega
        have hp : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (k - j))
            (((k - j : ℕ) : ℂ) * (t : ℂ) ^ (k - 1 - j)) t := by
          rw [hkj]
          simpa using (hasDerivAt_pow ((k - 1 - j) + 1) (t : ℂ)).comp_ofReal
        have hdiv := (hp.div_const ((k - j).factorial : ℂ)).div_const (w ^ (j + 1))
        convert hdiv using 1
        rw [hkj, Nat.factorial_succ, Nat.cast_mul]
        have hne : (((k - 1 - j) + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k - 1 - j)
        field_simp [hne]
    convert hsum using 1
    have hnot : (∑ j ∈ Finset.range (k + 1),
        if j = k then (0 : ℂ) else (t : ℂ) ^ (k - 1 - j) / ((k - 1 - j).factorial : ℂ) / w ^ (j + 1)) =
        w * ∑ j ∈ Finset.range k,
          (t : ℂ) ^ (k - (j + 1)) / ((k - (j + 1)).factorial : ℂ) / w ^ (j + 2) := by
      rw [Finset.sum_range_succ, ite_eq_left rfl, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hlt : j < k := Finset.mem_range.mp hj
      rw [ite_eq_right hlt.ne, show k - (j + 1) = k - 1 - j by omega, pow_succ]
      field_simp [hw0]
      ring
    rw [hnot, Finset.sum_range_succ']
    simp only [Nat.sub_zero, zero_add, pow_one]
    have h0 : w * ((t : ℂ) ^ k / (k.factorial : ℂ) / w) = (t : ℂ) ^ k / (k.factorial : ℂ) := by
      field_simp [hw0]
    rw [show w * ((∑ j ∈ Finset.range k,
        (t : ℂ) ^ (k - (j + 1)) / ((k - (j + 1)).factorial : ℂ) / w ^ (j + 2)) +
        (t : ℂ) ^ k / (k.factorial : ℂ) / w) =
        w * (∑ j ∈ Finset.range k,
          (t : ℂ) ^ (k - (j + 1)) / ((k - (j + 1)).factorial : ℂ) / w ^ (j + 2)) +
        w * ((t : ℂ) ^ k / (k.factorial : ℂ) / w) by ring, h0]
    ring
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((-2 : ℂ) * (x : ℂ)))
      ((-2 : ℂ) * Complex.exp ((-2 : ℂ) * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun z : ℂ => (-2 : ℂ) * z) (-2 : ℂ) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul (-2 : ℂ)
    simpa [Function.comp_def, mul_comm] using
      ((Complex.hasDerivAt_exp ((-2 : ℂ) * (t : ℂ))).comp (t : ℂ) hlin).comp_ofReal
  have houter : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (m + 1),
        (2 : ℂ) ^ k * ∑ j ∈ Finset.range (k + 1),
          (x : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1))
      (∑ k ∈ Finset.range (m + 1), (2 : ℂ) ^ k *
        (w * (∑ j ∈ Finset.range (k + 1),
          (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1)) -
          (t : ℂ) ^ k / (k.factorial : ℂ))) t := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (hS k).const_mul ((2 : ℂ) ^ k)
  have hprod : HasDerivAt (poissonH m z)
      ((-2 : ℂ) * Complex.exp ((-2 : ℂ) * (t : ℂ)) *
        (∑ k ∈ Finset.range (m + 1), (2 : ℂ) ^ k * ∑ j ∈ Finset.range (k + 1),
          (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1)) +
        Complex.exp ((-2 : ℂ) * (t : ℂ)) *
        (∑ k ∈ Finset.range (m + 1), (2 : ℂ) ^ k *
          (w * (∑ j ∈ Finset.range (k + 1),
            (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1)) -
            (t : ℂ) ^ k / (k.factorial : ℂ)))) t :=
    hexp.mul houter
  convert hprod using 1
  unfold poissonH poissonG
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.mul_sum]
  have h1 : (∑ k ∈ Finset.range (m + 1),
      (2 : ℂ) ^ k * w * ∑ j ∈ Finset.range (k + 1),
        (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1)) =
      w * ∑ k ∈ Finset.range (m + 1),
        (2 : ℂ) ^ k * ∑ j ∈ Finset.range (k + 1),
          (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  have h2 : (∑ k ∈ Finset.range (m + 1), (2 : ℂ) ^ k * ((t : ℂ) ^ k / (k.factorial : ℂ))) =
      ∑ k ∈ Finset.range (m + 1), (2 * (t : ℂ)) ^ k / (k.factorial : ℂ) := by
    apply Finset.sum_congr rfl; intro k _; rw [mul_pow]; ring
  rw [h1, h2]
  dsimp [w]
  ring

set_option maxHeartbeats 1500000 in
lemma integral_poissonG_mul_poissonH (m : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    (∫ t : ℝ in Ioi 0, (poissonG m t : ℂ) * poissonH m z t) = poissonTransform m z := by
  let w : ℂ := (2 : ℂ) + z
  have hrew : (fun t : ℝ => (poissonG m t : ℂ) * poissonH m z t) =
      fun t : ℝ => ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
        ((2 : ℂ) ^ (l + k) / ((l.factorial : ℂ) * ((k - j).factorial : ℂ) * w ^ (j + 1))) *
          ((t : ℂ) ^ (l + (k - j)) * Complex.exp (-(4 : ℂ) * (t : ℂ))) := by
    funext t
    unfold poissonG poissonH
    push_cast
    have hexp : Complex.exp (-2 * (t : ℂ)) * Complex.exp (-2 * (t : ℂ)) =
        Complex.exp (-(4 : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [show Complex.exp (-2 * (t : ℂ)) *
        (∑ l ∈ Finset.range (m + 1), (2 * (t : ℂ)) ^ l / (l.factorial : ℂ)) *
        (Complex.exp (-2 * (t : ℂ)) * ∑ k ∈ Finset.range (m + 1), (2 : ℂ) ^ k *
          ∑ j ∈ Finset.range (k + 1), (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1)) =
        Complex.exp (-(4 : ℂ) * (t : ℂ)) *
          ((∑ l ∈ Finset.range (m + 1), (2 * (t : ℂ)) ^ l / (l.factorial : ℂ)) *
            (∑ k ∈ Finset.range (m + 1), (2 : ℂ) ^ k *
              ∑ j ∈ Finset.range (k + 1), (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / w ^ (j + 1))) by
          rw [← hexp]; ring]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_pow, pow_add, pow_add]
    ring
  have hint (l k j : ℕ) :
      MeasureTheory.IntegrableOn (fun t : ℝ =>
        ((2 : ℂ) ^ (l + k) / ((l.factorial : ℂ) * ((k - j).factorial : ℂ) * w ^ (j + 1))) *
          ((t : ℂ) ^ (l + (k - j)) * Complex.exp (-(4 : ℂ) * (t : ℂ)))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi (l + (k - j)) (w := (4 : ℂ)) (by norm_num)).const_mul _
  rw [hrew, MeasureTheory.integral_finsetSum _ (fun l _ =>
    MeasureTheory.integrable_finsetSum _ (fun k _ =>
      MeasureTheory.integrable_finsetSum _ (fun j _ => hint l k j)))]
  have hstep :
      (∑ l ∈ Finset.range (m + 1),
        ∫ t : ℝ in Ioi 0, ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          ((2 : ℂ) ^ (l + k) / ((l.factorial : ℂ) * ((k - j).factorial : ℂ) * w ^ (j + 1))) *
            ((t : ℂ) ^ (l + (k - j)) * Complex.exp (-(4 : ℂ) * (t : ℂ)))) =
      ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
        ((2 : ℂ) ^ j / (4 : ℂ)) *
          ((Nat.choose ((k - j) + l) (k - j) : ℂ) * (2 : ℂ) ^ (-(((k - j) + l : ℕ) : ℤ))) / w ^ (j + 1) := by
    apply Finset.sum_congr rfl; intro l _
    rw [MeasureTheory.integral_finsetSum _ (fun k _ =>
      MeasureTheory.integrable_finsetSum _ (fun j _ => hint l k j))]
    apply Finset.sum_congr rfl; intro k _
    rw [MeasureTheory.integral_finsetSum _ (fun j _ => hint l k j)]
    apply Finset.sum_congr rfl; intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi (l + (k - j)) (by norm_num)]
    have ha : l + (k - j) = (k - j) + l := add_comm _ _
    have hch : (Nat.choose ((k - j) + l) (k - j) : ℂ) *
        (((k - j).factorial : ℂ) * (l.factorial : ℂ)) = (((k - j) + l).factorial : ℂ) := by
      have h : ((k - j) + l).choose (k - j) * ((k - j).factorial * l.factorial) =
          ((k - j) + l).factorial := by
        rw [Nat.choose_symm_add, ← mul_assoc]
        exact Nat.add_choose_mul_factorial_mul_factorial (k - j) l
      exact_mod_cast h
    have hpow4 : (4 : ℂ) ^ ((k - j) + l + 1) =
        4 * (2 : ℂ) ^ ((k - j) + l) * (2 : ℂ) ^ ((k - j) + l) := by
      rw [pow_succ', show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]; ring
    have hlk : l + k = ((k - j) + l) + j := by omega
    rw [ha, hpow4, ← hch, hlk, pow_add, zpow_neg, zpow_natCast]
    have hfl : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    have hfa : ((k - j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
    have h2p : (2 : ℂ) ^ ((k - j) + l) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hfl, hfa, h2p]
  rw [hstep]
  -- Swap sum order `(l, k, j)` -> `(j, a = k - j, l)`.
  let F : ℕ → ℕ → ℕ → ℂ := fun j a l =>
    ((2 : ℂ) ^ j / (4 : ℂ)) *
      ((Nat.choose (a + l) a : ℂ) * (2 : ℂ) ^ (-((a + l : ℕ) : ℤ))) / w ^ (j + 1)
  have hinner (l : ℕ) :
      (∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1), F j (k - j) l) =
      ∑ j ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m + 1 - j), F j a l := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_bij (fun p _ => (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ))
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
        simpa [h2] using (Sigma.ext_iff.mp heq).2
      exact Sigma.ext (by omega) (by rw [h2])
    · rintro ⟨j, a⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨a + j, j⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp
    · intro p _; rfl
  change (∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
    F j (k - j) l) = _
  simp_rw [hinner]
  rw [Finset.sum_comm]
  unfold poissonTransform poissonCoeff
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro l _
  dsimp [F, w]

set_option maxHeartbeats 1500000 in
lemma poissonTransform_re_ge_half_norm_sq (m : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    (1 / 2 : ℝ) * ‖poissonH m z 0‖ ^ 2 ≤ (poissonTransform m z).re := by
  let h : ℝ → ℂ := poissonH m z
  have hnorm_deriv (t : ℝ) :
      HasDerivAt (fun x : ℝ => ‖h x‖ ^ 2)
        (2 * z.re * ‖h t‖ ^ 2 - 2 * (poissonG m t * (h t).re)) t := by
    have hd := hasDerivAt_poissonH m hz t
    have hre : HasDerivAt (fun x : ℝ => (h x).re)
        (z.re * (h t).re - z.im * (h t).im - poissonG m t) t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
      simpa [Function.comp_def, Complex.sub_re, Complex.mul_re, Complex.ofReal_re] using h1
    have him : HasDerivAt (fun x : ℝ => (h x).im)
        (z.re * (h t).im + z.im * (h t).re) t := by
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
      simpa [Function.comp_def, Complex.sub_im, Complex.mul_im, Complex.ofReal_im] using h1
    have hsq_eq : (fun x : ℝ => ‖h x‖ ^ 2) = fun x => (h x).re ^ 2 + (h x).im ^ 2 := by
      funext x; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq_eq]
    have hsum := (hre.pow 2).add (him.pow 2)
    convert hsum using 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hpoly_bound : ∃ C_h : ℝ, 0 ≤ C_h ∧ ∀ t : ℝ, 0 ≤ t →
      ‖h t‖ ≤ C_h * (1 + t) ^ m * Real.exp (-2 * t) := by
    let C_h : ℝ := ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1),
      (1 / ((k - j).factorial : ℝ)) / ‖(2 : ℂ) + z‖ ^ (j + 1)
    refine ⟨C_h, Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun _ _ => by positivity))), ?_⟩
    intro t ht
    dsimp [h, poissonH]
    rw [norm_mul, Complex.norm_exp]
    have hexp : ((-2 : ℂ) * (t : ℂ)).re = -2 * t := by simp
    rw [hexp]
    calc
      Real.exp (-2 * t) * ‖∑ k ∈ Finset.range (m + 1), (2 : ℂ) ^ k *
          ∑ j ∈ Finset.range (k + 1), (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / ((2 : ℂ) + z) ^ (j + 1)‖
          ≤ Real.exp (-2 * t) * (C_h * (1 + t) ^ m) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.sum_mul]
            apply Finset.sum_le_sum
            intro k hk
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.sum_mul]
            apply Finset.sum_le_sum
            intro j hj
            rw [norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ht, Complex.norm_natCast]
            have htk : t ^ (k - j) ≤ (1 + t) ^ m := by
              calc
                t ^ (k - j) ≤ (1 + t) ^ (k - j) := pow_le_pow_left₀ ht (by linarith) _
                _ ≤ (1 + t) ^ m := pow_le_pow_right₀ (by linarith) (by omega)
            calc
              t ^ (k - j) / ((k - j).factorial : ℝ) / ‖(2 : ℂ) + z‖ ^ (j + 1)
                  ≤ (1 + t) ^ m / ((k - j).factorial : ℝ) / ‖(2 : ℂ) + z‖ ^ (j + 1) :=
                    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right htk (by positivity)) (by positivity)
              _ = 1 / ((k - j).factorial : ℝ) / ‖(2 : ℂ) + z‖ ^ (j + 1) * (1 + t) ^ m := by ring
      _ = C_h * (1 + t) ^ m * Real.exp (-2 * t) := by ring
  obtain ⟨C_h, hCh, hhb⟩ := hpoly_bound
  have hh_cont : Continuous h :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_poissonH m hz t).continuousAt
  have hnorm_sq_int : MeasureTheory.IntegrableOn (fun t : ℝ => ‖h t‖ ^ 2) (Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun t : ℝ => (C_h ^ 2 * (2 : ℝ) ^ (2 * m)) * (1 + t ^ (2 * m)) * Real.exp (-4 * t)) (Ioi 0) := by
      have hr0 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-4 * t)) (Ioi 0) := by
        have h0 := integrableOn_pow_mul_exp_neg_Ioi_real 0 (r := 4) (by norm_num)
        simpa using h0
      have hrm : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (2 * m) * Real.exp (-4 * t)) (Ioi 0) :=
        integrableOn_pow_mul_exp_neg_Ioi_real (2 * m) (r := 4) (by norm_num)
      have hadd : MeasureTheory.IntegrableOn
          (fun t : ℝ => (C_h ^ 2 * (2 : ℝ) ^ (2 * m)) * (Real.exp (-4 * t) + t ^ (2 * m) * Real.exp (-4 * t))) (Ioi 0) :=
        (hr0.add hrm).const_mul (C_h ^ 2 * (2 : ℝ) ^ (2 * m))
      refine hadd.congr_fun (fun t _ => ?_) measurableSet_Ioi
      ring
    refine hdom.mono' ?_ ?_
    · exact ((hh_cont.norm).pow 2).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hhb t ht0) 2
      have h2 : (1 + t) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * (1 + t ^ (2 * m)) := by
        rcases le_total t 1 with hle | hle
        · calc
            (1 + t) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_left₀ (by linarith) (by linarith) _
            _ ≤ (2 : ℝ) ^ (2 * m) * (1 + t ^ (2 * m)) :=
              le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht0 (2 * m)])
        · calc
            (1 + t) ^ (2 * m) ≤ (2 * t) ^ (2 * m) := pow_le_pow_left₀ (by linarith) (by linarith) _
            _ = (2 : ℝ) ^ (2 * m) * t ^ (2 * m) := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ (2 * m) * (1 + t ^ (2 * m)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hexp : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by
        rw [pow_two, ← Real.exp_add]; congr 1; ring
      calc
        ‖h t‖ ^ 2 ≤ (C_h * (1 + t) ^ m * Real.exp (-2 * t)) ^ 2 := h1
        _ = C_h ^ 2 * (1 + t) ^ (2 * m) * Real.exp (-4 * t) := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 2, hexp]
        _ ≤ C_h ^ 2 * ((2 : ℝ) ^ (2 * m) * (1 + t ^ (2 * m))) * Real.exp (-4 * t) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (Real.exp_pos _).le
        _ = C_h ^ 2 * (2 : ℝ) ^ (2 * m) * (1 + t ^ (2 * m)) * Real.exp (-4 * t) := by ring
  have hgh_int : MeasureTheory.IntegrableOn (fun t : ℝ => poissonG m t * (h t).re) (Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun t : ℝ => (C_h * (2 : ℝ) ^ m) * (1 + t ^ m) * Real.exp (-2 * t)) (Ioi 0) := by
      have hr0 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-2 * t)) (Ioi 0) := by
        have h0 := integrableOn_pow_mul_exp_neg_Ioi_real 0 (r := 2) (by norm_num)
        simpa using h0
      have hrm : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-2 * t)) (Ioi 0) :=
        integrableOn_pow_mul_exp_neg_Ioi_real m (r := 2) (by norm_num)
      have hadd : MeasureTheory.IntegrableOn
          (fun t : ℝ => (C_h * (2 : ℝ) ^ m) * (Real.exp (-2 * t) + t ^ m * Real.exp (-2 * t))) (Ioi 0) :=
        (hr0.add hrm).const_mul (C_h * (2 : ℝ) ^ m)
      refine hadd.congr_fun (fun t _ => ?_) measurableSet_Ioi
      ring
    refine hdom.mono' ?_ ?_
    · have hcG : Continuous (poissonG m) := by unfold poissonG; fun_prop
      exact (hcG.mul (Complex.continuous_re.comp hh_cont)).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonG_nonneg m ht0)]
      have h1 : (1 + t) ^ m ≤ (2 : ℝ) ^ m * (1 + t ^ m) := by
        rcases le_total t 1 with hle | hle
        · calc
            (1 + t) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) _
            _ ≤ (2 : ℝ) ^ m * (1 + t ^ m) :=
              le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht0 m])
        · calc
            (1 + t) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) _
            _ = (2 : ℝ) ^ m * t ^ m := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ m * (1 + t ^ m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc
        poissonG m t * |(h t).re| ≤ 1 * ‖h t‖ :=
          mul_le_mul (poissonG_le_one m ht0) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
        _ ≤ C_h * (1 + t) ^ m * Real.exp (-2 * t) := by rw [one_mul]; exact hhb t ht0
        _ ≤ C_h * ((2 : ℝ) ^ m * (1 + t ^ m)) * Real.exp (-2 * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCh) (Real.exp_pos _).le
        _ = C_h * (2 : ℝ) ^ m * (1 + t ^ m) * Real.exp (-2 * t) := by ring
  have htend : Tendsto (fun t : ℝ => ‖h t‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero'
      (g := fun t : ℝ => (C_h ^ 2 * (2 : ℝ) ^ (2 * m)) * (t ^ (2 * m) * Real.exp (-4 * t)))
      (Eventually.of_forall (fun _ => sq_nonneg _)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hhb t (by linarith)) 2
      have h2 : (1 + t) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      have hexp : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by
        rw [pow_two, ← Real.exp_add]; congr 1; ring
      calc
        ‖h t‖ ^ 2 ≤ (C_h * (1 + t) ^ m * Real.exp (-2 * t)) ^ 2 := h1
        _ ≤ (C_h * (2 * t) ^ m * Real.exp (-2 * t)) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCh) (Real.exp_pos _).le) 2
        _ = (C_h ^ 2 * (2 : ℝ) ^ (2 * m)) * (t ^ (2 * m) * Real.exp (-4 * t)) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2, hexp]; ring
    · have h0 := tendsto_pow_mul_exp_neg_atTop (2 * m) (w := (4 : ℂ)) (by norm_num)
      have hr : Tendsto (fun t : ℝ => t ^ (2 * m) * Real.exp (-4 * t)) atTop (𝓝 0) := by
        have hre := (Complex.continuous_re.tendsto 0).comp h0
        simp only [Complex.zero_re] at hre
        refine hre.congr fun t => ?_
        have hcast : ((t : ℂ) ^ (2 * m) * Complex.exp (-(4 : ℂ) * (t : ℂ))) =
            ((t ^ (2 * m) * Real.exp (-4 * t) : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
          push_cast; ring
        change ((t : ℂ) ^ (2 * m) * Complex.exp (-(4 : ℂ) * (t : ℂ))).re = _
        rw [hcast, Complex.ofReal_re]
      simpa using hr.const_mul (C_h ^ 2 * (2 : ℝ) ^ (2 * m))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hnorm_deriv t)
    ((hnorm_sq_int.const_mul (2 * z.re)).sub (hgh_int.const_mul 2)) htend
  rw [MeasureTheory.integral_sub (hnorm_sq_int.const_mul (2 * z.re)) (hgh_int.const_mul 2),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, zero_sub] at hftc
  have hgh_eq : (∫ t : ℝ in Ioi 0, poissonG m t * (h t).re) = (poissonTransform m z).re := by
    have hc := congrArg Complex.re (integral_poissonG_mul_poissonH m hz)
    have hre_int : (∫ t : ℝ in Ioi 0, (poissonG m t : ℂ) * h t).re =
        ∫ t : ℝ in Ioi 0, poissonG m t * (h t).re := by
      change Complex.reCLM (∫ t : ℝ in Ioi 0, (poissonG m t : ℂ) * h t) = _
      rw [← Complex.reCLM.integral_comp_comm]
      · congr 1; funext t; simp [Complex.re_ofReal_mul]
      · have hrew : (fun t : ℝ => (poissonG m t : ℂ) * h t) =
            fun t : ℝ => ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
              ((2 : ℂ) ^ (l + k) / ((l.factorial : ℂ) * ((k - j).factorial : ℂ) * ((2 : ℂ) + z) ^ (j + 1))) *
                ((t : ℂ) ^ (l + (k - j)) * Complex.exp (-(4 : ℂ) * (t : ℂ))) := by
          funext t; dsimp [h]; unfold poissonG poissonH; push_cast
          have hexp : Complex.exp (-2 * (t : ℂ)) * Complex.exp (-2 * (t : ℂ)) =
              Complex.exp (-(4 : ℂ) * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
          rw [show Complex.exp (-2 * (t : ℂ)) *
              (∑ l ∈ Finset.range (m + 1), (2 * (t : ℂ)) ^ l / (l.factorial : ℂ)) *
              (Complex.exp (-2 * (t : ℂ)) * ∑ k ∈ Finset.range (m + 1), (2 : ℂ) ^ k *
                ∑ j ∈ Finset.range (k + 1), (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / ((2 : ℂ) + z) ^ (j + 1)) =
              Complex.exp (-(4 : ℂ) * (t : ℂ)) *
                ((∑ l ∈ Finset.range (m + 1), (2 * (t : ℂ)) ^ l / (l.factorial : ℂ)) *
                  (∑ k ∈ Finset.range (m + 1), (2 : ℂ) ^ k *
                    ∑ j ∈ Finset.range (k + 1), (t : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / ((2 : ℂ) + z) ^ (j + 1))) by
                rw [← hexp]; ring]
          rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _
          rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
          rw [mul_pow, pow_add, pow_add]; simp only [div_eq_mul_inv, mul_inv]; ring
        rw [hrew]
        exact MeasureTheory.integrable_finsetSum _ (fun l _ =>
          MeasureTheory.integrable_finsetSum _ (fun k _ =>
            MeasureTheory.integrable_finsetSum _ (fun j _ =>
              (integrableOn_pow_mul_exp_neg_Ioi (l + (k - j)) (w := (4 : ℂ)) (by norm_num)).const_mul _)))
    rw [← hre_int]
    exact hc
  have hnonneg : 0 ≤ 2 * z.re * ∫ t : ℝ in Ioi 0, ‖h t‖ ^ 2 :=
    mul_nonneg (by linarith) (MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _))
  rw [hgh_eq] at hftc
  linarith

lemma poissonTransform_re_nonneg (m : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    0 ≤ (poissonTransform m z).re :=
  (mul_nonneg (by norm_num) (sq_nonneg _)).trans (poissonTransform_re_ge_half_norm_sq m hz)

lemma poissonTransform_real_lower (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / (10 * ((m + 1 : ℕ) : ℝ))) :
    (((m + 1 : ℕ) : ℝ) ^ 2) / 32 ≤ (poissonTransform m (x : ℂ)).re := by
  have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have h0_eq : poissonH m (x : ℂ) 0 =
      ((∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k / (2 + x) ^ (k + 1) : ℝ) : ℂ) := by
    unfold poissonH
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_range_succ]
    have hzero : (∑ j ∈ Finset.range k,
        (0 : ℂ) ^ (k - j) / ((k - j).factorial : ℂ) / ((2 : ℂ) + (x : ℂ)) ^ (j + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : k - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow hne]
    rw [hzero, zero_add, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  have hbase_le : (1 + x / 2) ^ (m + 1) ≤ 2 := by
    have h1 : (1 + x / 2) ^ (m + 1) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * (x / 2)) := by
      calc
        (1 + x / 2) ^ (m + 1) ≤ (Real.exp (x / 2)) ^ (m + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (x / 2)]) _
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * (x / 2)) := (Real.exp_nat_mul _ _).symm
    have h2 : ((m + 1 : ℕ) : ℝ) * (x / 2) ≤ 1 / 20 := by
      have hx' := mul_le_mul_of_nonneg_left hx hm0.le
      have he : ((m + 1 : ℕ) : ℝ) * (1 / (10 * ((m + 1 : ℕ) : ℝ))) = 1 / 10 := by
        field_simp [hm0.ne']
      linarith
    have h3 : Real.exp (1 / 20 : ℝ) ≤ 2 := by
      have := Real.add_one_le_exp (-(1 / 20 : ℝ))
      have hpos := Real.exp_pos (1 / 20 : ℝ)
      rw [Real.exp_neg] at this
      have hmul := mul_le_mul_of_nonneg_right this hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3)
  have hsum_ge : ((m + 1 : ℕ) : ℝ) / 4 ≤
      ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k / (2 + x) ^ (k + 1) := by
    calc
      ((m + 1 : ℕ) : ℝ) / 4 = ∑ _k ∈ Finset.range (m + 1), (1 / 4 : ℝ) := by
            simp [div_eq_mul_inv]
      _ ≤ ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k / (2 + x) ^ (k + 1) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk1 : k + 1 ≤ m + 1 := by have := Finset.mem_range.mp hk; omega
            have hpow : (1 + x / 2) ^ (k + 1) ≤ 2 :=
              (pow_le_pow_right₀ (by linarith) hk1).trans hbase_le
            have hrew : (2 : ℝ) ^ k / (2 + x) ^ (k + 1) =
                (1 / 2 : ℝ) / (1 + x / 2) ^ (k + 1) := by
              rw [show (2 + x : ℝ) = 2 * (1 + x / 2) by ring, mul_pow, pow_succ]
              have hne1 : (2 : ℝ) ^ k ≠ 0 := by positivity
              have hne2 : (1 + x / 2) ^ (k + 1) ≠ 0 := by positivity
              field_simp [hne1, hne2]
            rw [hrew, div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
  have hnorm_ge : ((m + 1 : ℕ) : ℝ) / 4 ≤ ‖poissonH m (x : ℂ) 0‖ := by
    rw [h0_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))]
    exact hsum_ge
  have hge := poissonTransform_re_ge_half_norm_sq m (z := (x : ℂ)) (by simpa using hx0)
  have hsq := pow_le_pow_left₀ (by positivity) hnorm_ge 2
  nlinarith

lemma iteratedDeriv_inv_sub (j : ℕ) {ρ w : ℂ} (hne : w ≠ ρ) :
    iteratedDeriv j (fun z : ℂ => (z - ρ)⁻¹) w =
      (-1 : ℂ) ^ j * (j.factorial : ℂ) / (w - ρ) ^ (j + 1) := by
  induction j generalizing w with
  | zero => simp [div_eq_mul_inv]
  | succ j ih =>
    have hev : (iteratedDeriv j (fun z : ℂ => (z - ρ)⁻¹)) =ᶠ[𝓝 w]
        (fun z : ℂ => (-1 : ℂ) ^ j * (j.factorial : ℂ) / (z - ρ) ^ (j + 1)) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with z hz
      exact ih hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hsub : HasDerivAt (fun z : ℂ => z - ρ) 1 w := (hasDerivAt_id w).sub_const ρ
    have hpow : HasDerivAt (fun z : ℂ => (z - ρ) ^ (j + 1))
        (((j + 1 : ℕ) : ℂ) * (w - ρ) ^ j) w := by
      have h1 := (hasDerivAt_pow (j + 1) (w - ρ)).comp w hsub
      simpa [Function.comp_def] using h1
    have hden : (w - ρ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
    have hdiv : HasDerivAt (fun z : ℂ => (-1 : ℂ) ^ j * (j.factorial : ℂ) / (z - ρ) ^ (j + 1))
        ((0 * (w - ρ) ^ (j + 1) - (-1 : ℂ) ^ j * (j.factorial : ℂ) * (((j + 1 : ℕ) : ℂ) * (w - ρ) ^ j)) /
          ((w - ρ) ^ (j + 1)) ^ 2) w :=
      (hasDerivAt_const w ((-1 : ℂ) ^ j * (j.factorial : ℂ))).div hpow hden
    rw [hdiv.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
    have hwr : w - ρ ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hwr]
    ring

/-- The Poisson-tail prime test linear combination of `iteratedDeriv j (-logDeriv L)`. -/
noncomputable def poissonPrimeTest (m : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (α : ℝ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1),
    ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j) * ((-1 : ℂ) ^ j / (j.factorial : ℂ)) *
      iteratedDeriv j (fun z => -logDeriv χ.LFunction z) (s + ((2 / α : ℝ) : ℂ))

lemma logMul_iterate_apply (j : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    (LSeries.logMul^[j] f) n = (Complex.log (n : ℂ)) ^ j * f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ']
    ring

lemma abscissaOfAbsConv_twist_vonMangoldt_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    LSeries.abscissaOfAbsConv
      ((fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro σ hσ
  exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa using hσ)

set_option maxHeartbeats 1500000 in
lemma poissonPrimeTest_eq_tsum (m : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : 1 < s.re + 2 / α) :
    poissonPrimeTest m χ α s =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else
        χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) *
          (poissonWeight m (Real.log (n : ℝ) / α) : ℂ) := by
  let fχ : ℕ → ℂ :=
    (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
  let w : ℂ := s + ((2 / α : ℝ) : ℂ)
  have hw1 : 1 < w.re := by simpa [w] using hs
  have habs : LSeries.abscissaOfAbsConv fχ < w.re :=
    (abscissaOfAbsConv_twist_vonMangoldt_le_one χ).trans_lt (by exact_mod_cast hw1)
  have hev : (fun z => -logDeriv χ.LFunction z) =ᶠ[𝓝 w] LSeries fχ := by
    filter_upwards [(continuous_re.tendsto w).eventually (lt_mem_nhds hw1)] with z hz
    exact neg_logDeriv_LFunction_eq_LSeries χ hz
  have hterm (j : ℕ) :
      ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j) * ((-1 : ℂ) ^ j / (j.factorial : ℂ)) *
        iteratedDeriv j (fun z => -logDeriv χ.LFunction z) w =
      ∑' n : ℕ, ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j / (j.factorial : ℂ)) *
        LSeries.term (LSeries.logMul^[j] fχ) w n := by
    rw [hev.iteratedDeriv_eq j, LSeries_iteratedDeriv j habs, LSeries,
      ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination
      ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j / (j.factorial : ℂ) *
        LSeries.term (LSeries.logMul^[j] fχ) w n) * hsign
  have hsum_j (j : ℕ) :
      Summable (fun n : ℕ => ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j / (j.factorial : ℂ)) *
        LSeries.term (LSeries.logMul^[j] fχ) w n) := by
    have hsj : LSeriesSummable (LSeries.logMul^[j] fχ) w := by
      apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
      rw [LSeries.abscissaOfAbsConv_logPowMul]
      exact habs
    exact hsj.mul_left _
  unfold poissonPrimeTest
  simp_rw [show s + ((2 / α : ℝ) : ℂ) = w from rfl, hterm]
  rw [← Summable.tsum_finsetSum (fun j _ => hsum_j j)]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · rw [ite_eq_right hn]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcpow : (n : ℂ) ^ (-w) = (n : ℂ) ^ (-s) * (Real.exp (-2 * (Real.log (n : ℝ) / α)) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hnpos.le]
      dsimp [w]
      push_cast
      ring
    unfold poissonWeight
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [LSeries.term_of_ne_zero hn, logMul_iterate_apply]
    dsimp [fχ]
    have hrexp : (Real.exp (-2 * (Real.log (n : ℝ) / α)) : ℂ) =
        Complex.exp (-2 * (Complex.log (n : ℂ) / (α : ℂ))) := by
      rw [Complex.ofReal_exp]; congr 1
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_log hnpos.le, Complex.ofReal_natCast]
      push_cast; ring
    rw [show (Complex.log (n : ℂ) ^ j * (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ))) / (n : ℂ) ^ w =
        (Complex.log (n : ℂ) ^ j * (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ))) * ((n : ℂ) ^ w)⁻¹ from
          div_eq_mul_inv _ _,
      ← Complex.cpow_neg, hcpow, hrexp, div_pow]
    ring

set_option maxHeartbeats 1500000 in
lemma poissonPrimeTest_quad_four_nonneg (m : ℕ) {q : ℕ} [NeZero q]
    {χ₁ : DirichletCharacter ℂ q} (hχ1 : χ₁ ^ 2 = 1) (ψ : DirichletCharacter ℂ q)
    {α σ γ : ℝ} (hα : 0 < α) (hσ : 1 < σ + 2 / α) :
    0 ≤ (poissonPrimeTest m (1 : DirichletCharacter ℂ q) α (σ : ℂ)).re +
      (poissonPrimeTest m χ₁ α (σ : ℂ)).re +
      (poissonPrimeTest m ψ α (⟨σ, γ⟩ : ℂ)).re +
      (poissonPrimeTest m (χ₁ * ψ) α (⟨σ, γ⟩ : ℂ)).re := by
  have hsum (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re + 2 / α) :
      Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
        χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) *
          (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)) := by
    let fχ : ℕ → ℂ :=
      (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
    let w : ℂ := s + ((2 / α : ℝ) : ℂ)
    have hw1 : 1 < w.re := by simpa [w] using hs
    have habs : LSeries.abscissaOfAbsConv fχ < w.re :=
      (abscissaOfAbsConv_twist_vonMangoldt_le_one χ).trans_lt (by exact_mod_cast hw1)
    have hsum_j (j : ℕ) :
        Summable (fun n : ℕ => ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j / (j.factorial : ℂ)) *
          LSeries.term (LSeries.logMul^[j] fχ) w n) := by
      have hsj : LSeriesSummable (LSeries.logMul^[j] fχ) w := by
        apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
        rw [LSeries.abscissaOfAbsConv_logPowMul]; exact habs
      exact hsj.mul_left _
    have hfin := summable_sum (s := Finset.range (m + 1)) (fun j _ => hsum_j j)
    refine hfin.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · rw [ite_eq_right hn]
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcpow : (n : ℂ) ^ (-w) = (n : ℂ) ^ (-s) * (Real.exp (-2 * (Real.log (n : ℝ) / α)) : ℂ) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hnpos.le]; dsimp [w]; push_cast; ring
      unfold poissonWeight; push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [LSeries.term_of_ne_zero hn, logMul_iterate_apply]
      dsimp [fχ]
      have hrexp : (Real.exp (-2 * (Real.log (n : ℝ) / α)) : ℂ) =
          Complex.exp (-2 * (Complex.log (n : ℂ) / (α : ℂ))) := by
        rw [Complex.ofReal_exp]; congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_log hnpos.le, Complex.ofReal_natCast]
        push_cast; ring
      rw [show (Complex.log (n : ℂ) ^ j * (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ))) / (n : ℂ) ^ w =
          (Complex.log (n : ℂ) ^ j * (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ))) * ((n : ℂ) ^ w)⁻¹ from
            div_eq_mul_inv _ _,
        ← Complex.cpow_neg, hcpow, hrexp, div_pow]
      ring
  have hs0 := hsum 1 (σ : ℂ) (by simpa using hσ)
  have hs1 := hsum χ₁ (σ : ℂ) (by simpa using hσ)
  have hs2 := hsum ψ (⟨σ, γ⟩ : ℂ) (by simpa using hσ)
  have hs3 := hsum (χ₁ * ψ) (⟨σ, γ⟩ : ℂ) (by simpa using hσ)
  rw [poissonPrimeTest_eq_tsum m 1 hα (by simpa using hσ),
    poissonPrimeTest_eq_tsum m χ₁ hα (by simpa using hσ),
    poissonPrimeTest_eq_tsum m ψ hα (by simpa using hσ),
    poissonPrimeTest_eq_tsum m (χ₁ * ψ) hα (by simpa using hσ),
    Complex.re_tsum hs0, Complex.re_tsum hs1, Complex.re_tsum hs2, Complex.re_tsum hs3]
  have hr0 : Summable (fun n : ℕ => (if n = 0 then (0 : ℂ) else
      (1 : DirichletCharacter ℂ q) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
        (n : ℂ) ^ (-(σ : ℂ)) * (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)).re) :=
    Complex.reCLM.summable hs0
  have hr1 : Summable (fun n : ℕ => (if n = 0 then (0 : ℂ) else
      χ₁ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
        (n : ℂ) ^ (-(σ : ℂ)) * (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)).re) :=
    Complex.reCLM.summable hs1
  have hr2 : Summable (fun n : ℕ => (if n = 0 then (0 : ℂ) else
      ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
        (n : ℂ) ^ (-(⟨σ, γ⟩ : ℂ)) * (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)).re) :=
    Complex.reCLM.summable hs2
  have hr3 : Summable (fun n : ℕ => (if n = 0 then (0 : ℂ) else
      (χ₁ * ψ) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
        (n : ℂ) ^ (-(⟨σ, γ⟩ : ℂ)) * (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)).re) :=
    Complex.reCLM.summable hs3
  rw [← Summable.tsum_add hr0 hr1, ← Summable.tsum_add (hr0.add hr1) hr2,
    ← Summable.tsum_add ((hr0.add hr1).add hr2) hr3]
  apply tsum_nonneg
  intro n
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [ite_eq_right hn]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlog0 : 0 ≤ Real.log (n : ℝ) / α :=
      div_nonneg (Real.log_natCast_nonneg n) hα.le
    have hW0 : 0 ≤ poissonWeight m (Real.log (n : ℝ) / α) := poissonWeight_nonneg m hlog0
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hcpow0 : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hnpos.le]
    have hcpow1 : (n : ℂ) ^ (-(⟨σ, γ⟩ : ℂ)) =
        (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-((γ * Real.log (n : ℝ) : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        show -(⟨σ, γ⟩ : ℂ) = ((-σ : ℝ) : ℂ) + ((-γ : ℝ) : ℂ) * I by apply Complex.ext <;> simp,
        mul_add, Complex.exp_add, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnpos.le,
        ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hnpos]
      congr 2; push_cast; ring
    by_cases hu : IsUnit (n : ZMod q)
    · let c_n : ℝ := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) *
        poissonWeight m (Real.log (n : ℝ) / α)
      have hc_n : 0 ≤ c_n := mul_nonneg (mul_nonneg hΛ0 (Real.rpow_nonneg hnpos.le _)) hW0
      let u : ℂ := ψ (n : ZMod q) * Complex.exp (-((γ * Real.log (n : ℝ) : ℝ) : ℂ) * I)
      have hu_norm : ‖u‖ ≤ 1 := by
        dsimp [u]
        rw [norm_mul,
          show (-((γ * Real.log (n : ℝ) : ℝ) : ℂ) * I) = ((-(γ * Real.log (n : ℝ)) : ℝ) : ℂ) * I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ψ.norm_le_one _
      have hu_re : -1 ≤ u.re := by
        have := neg_le_abs u.re
        have := (Complex.abs_re_le_norm u).trans hu_norm
        linarith
      have hsq : χ₁ (n : ZMod q) * χ₁ (n : ZMod q) = 1 := by
        have h := congrArg (fun f : DirichletCharacter ℂ q => f (n : ZMod q)) hχ1
        simpa [pow_two, MulChar.mul_apply, MulChar.one_apply hu] using h
      have ht0 : ((1 : DirichletCharacter ℂ q) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
          (n : ℂ) ^ (-(σ : ℂ)) * (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)).re = c_n := by
        rw [MulChar.one_apply hu, one_mul, hcpow0]
        simpa [c_n] using Complex.ofReal_re c_n
      have ht2 : (ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
          (n : ℂ) ^ (-(⟨σ, γ⟩ : ℂ)) * (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)).re = c_n * u.re := by
        rw [hcpow1, show ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
            (((n : ℝ) ^ (-σ) : ℝ) * Complex.exp (-((γ * Real.log (n : ℝ) : ℝ) : ℂ) * I)) *
            (poissonWeight m (Real.log (n : ℝ) / α) : ℂ) = (c_n : ℂ) * u by
              dsimp [c_n, u]; push_cast; ring, Complex.re_ofReal_mul]
      rcases mul_self_eq_one_iff.mp hsq with h1v | h1v
      · have ht1 : (χ₁ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
            (n : ℂ) ^ (-(σ : ℂ)) * (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)).re = c_n := by
          rw [h1v, one_mul, hcpow0]; simpa [c_n] using Complex.ofReal_re c_n
        have ht3 : ((χ₁ * ψ) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
            (n : ℂ) ^ (-(⟨σ, γ⟩ : ℂ)) * (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)).re = c_n * u.re := by
          rw [MulChar.mul_apply, h1v, one_mul]; exact ht2
        rw [ht0, ht1, ht2, ht3]
        nlinarith
      · have ht1 : (χ₁ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
            (n : ℂ) ^ (-(σ : ℂ)) * (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)).re = -c_n := by
          rw [h1v, neg_one_mul, neg_mul, neg_mul, Complex.neg_re, hcpow0]
          simpa [c_n] using congrArg Neg.neg (Complex.ofReal_re c_n)
        have ht3 : ((χ₁ * ψ) (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) *
            (n : ℂ) ^ (-(⟨σ, γ⟩ : ℂ)) * (poissonWeight m (Real.log (n : ℝ) / α) : ℂ)).re = -(c_n * u.re) := by
          rw [MulChar.mul_apply, h1v, neg_one_mul, neg_mul, neg_mul, neg_mul, Complex.neg_re]
          exact congrArg Neg.neg ht2
        rw [ht0, ht1, ht2, ht3]
        linarith
    · simp only [MulChar.map_nonunit _ hu, zero_mul, Complex.zero_re, add_zero]
      exact le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem poissonPrimeTest_partial_fraction_bound :
    ∃ C_pf : ℝ, 1 ≤ C_pf ∧ ∀ (m q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (σ γ : ℝ), 7 / 8 ≤ σ → σ < 1 →
      let α : ℝ := 1 / (1 - σ)
      ∃ Z : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ closedBall (⟨2, γ⟩ : ℂ) (33 / 20 : ℝ) ∧ regularizedL χ ρ = 0) ∧
        (poissonPrimeTest m χ α (⟨σ, γ⟩ : ℂ)).re ≤
          (principalFlag χ * (α : ℂ) * poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re +
          C_pf * logHeight q γ * ((m + 1 : ℕ) : ℝ) -
          α * ∑ ρ ∈ Z, (analyticOrderNatAt (regularizedL χ) ρ : ℝ) *
            (poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - ρ))).re := by
  obtain ⟨C, hC, hpf⟩ := regularizedL_partial_fraction_disk
  refine ⟨C, hC, ?_⟩
  intro m q _ χ σ γ hσ78 hσ1 α
  have hδ : 0 < 1 - σ := by linarith
  have hδ8 : 1 - σ ≤ 1 / 8 := by linarith
  have hα : 0 < α := by dsimp [α]; positivity
  have hα8 : 8 ≤ α := by
    dsimp [α]; rw [le_div_iff₀ hδ]; linarith
  obtain ⟨Z, hZ, G, hGdiff, hGbound, hGeq⟩ := hpf q χ γ
  refine ⟨Z, hZ, ?_⟩
  let s : ℂ := ⟨σ, γ⟩
  let w : ℂ := s + ((2 / α : ℝ) : ℂ)
  have hw_re : w.re = 2 - σ := by
    dsimp [w, s, α]; field_simp [hδ.ne']; ring
  have hw1 : 1 < w.re := by rw [hw_re]; linarith
  have hcb_sub : closedBall w (1 / 2 : ℝ) ⊆ ball (⟨2, γ⟩ : ℂ) (249 / 160 : ℝ) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    have hwc : ‖w - (⟨2, γ⟩ : ℂ)‖ ≤ 1 := by
      have he : w - (⟨2, γ⟩ : ℂ) = ((-σ : ℝ) : ℂ) := by
        apply Complex.ext
        · change w.re - 2 = -σ; linarith [hw_re]
        · simp [w, s]
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    calc
      ‖z - (⟨2, γ⟩ : ℂ)‖ = ‖(z - w) + (w - (⟨2, γ⟩ : ℂ))‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - (⟨2, γ⟩ : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := (add_le_add) hz hwc
      _ < 249 / 160 := by norm_num
  have hw_in : w ∈ ball (⟨2, γ⟩ : ℂ) (249 / 160 : ℝ) :=
    hcb_sub (mem_closedBall_self (by norm_num))
  have hev : (fun z => -logDeriv χ.LFunction z) =ᶠ[𝓝 w]
      (fun z => principalFlag χ / (z - 1) + G z -
        ∑ ρ ∈ Z, (analyticOrderNatAt (regularizedL χ) ρ : ℂ) / (z - ρ)) := by
    filter_upwards [isOpen_ball.mem_nhds hw_in,
      (continuous_re.tendsto w).eventually (lt_mem_nhds hw1)] with z hz1 hz2
    exact hGeq z hz1 hz2
  have hG_an : AnalyticAt ℂ G w :=
    (hGdiff.analyticOnNhd isOpen_ball) w hw_in
  have hne1 : w ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hw_re] at this; linarith
  have hneZ (ρ : ℂ) (hρ : ρ ∈ Z) : w ≠ ρ := by
    intro h
    have hρ1 : ρ.re ≤ 1 := by
      by_contra! hgt; exact regularizedL_ne_zero_right χ hgt ((hZ ρ).mp hρ).2
    have := congrArg Complex.re h
    linarith [hw1]
  have hcd_inv (ρ : ℂ) (hne : w ≠ ρ) (j : ℕ) :
      ContDiffAt ℂ j (fun z : ℂ => (z - ρ)⁻¹) w := by
    have han : AnalyticAt ℂ (fun z : ℂ => (z - ρ)⁻¹) w :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hne)
    exact han.contDiffAt.of_le le_top
  have hderiv_j (j : ℕ) :
      iteratedDeriv j (fun z => -logDeriv χ.LFunction z) w =
        principalFlag χ * ((-1 : ℂ) ^ j * (j.factorial : ℂ) / (w - 1) ^ (j + 1)) +
        iteratedDeriv j G w -
        ∑ ρ ∈ Z, (analyticOrderNatAt (regularizedL χ) ρ : ℂ) *
          ((-1 : ℂ) ^ j * (j.factorial : ℂ) / (w - ρ) ^ (j + 1)) := by
    rw [hev.iteratedDeriv_eq j]
    have hcd1 : ContDiffAt ℂ j (fun z : ℂ => principalFlag χ / (z - 1)) w := by
      simpa only [div_eq_mul_inv] using (contDiffAt_const).mul (hcd_inv 1 hne1 j)
    have hcdG : ContDiffAt ℂ j G w := hG_an.contDiffAt.of_le le_top
    have hcdZ : ContDiffAt ℂ j (fun z : ℂ =>
        ∑ ρ ∈ Z, (analyticOrderNatAt (regularizedL χ) ρ : ℂ) / (z - ρ)) w :=
      ContDiffAt.sum (fun ρ hρ => by
        simpa only [div_eq_mul_inv] using (contDiffAt_const).mul (hcd_inv ρ (hneZ ρ hρ) j))
    rw [iteratedDeriv_fun_sub (hcd1.add hcdG) hcdZ, iteratedDeriv_fun_add hcd1 hcdG]
    rw [iteratedDeriv_fun_sum (fun ρ hρ => by
      simpa only [div_eq_mul_inv] using (contDiffAt_const).mul (hcd_inv ρ (hneZ ρ hρ) j))]
    congr 1
    · congr 1
      · rw [show (fun z : ℂ => principalFlag χ / (z - 1)) = fun z => principalFlag χ * (z - 1)⁻¹ by
            funext z; exact div_eq_mul_inv _ _,
          iteratedDeriv_const_mul_field, iteratedDeriv_inv_sub j hne1]
    · apply Finset.sum_congr rfl
      intro ρ hρ
      rw [show (fun z : ℂ => (analyticOrderNatAt (regularizedL χ) ρ : ℂ) / (z - ρ)) =
            fun z => (analyticOrderNatAt (regularizedL χ) ρ : ℂ) * (z - ρ)⁻¹ by
          funext z; exact div_eq_mul_inv _ _,
        iteratedDeriv_const_mul_field, iteratedDeriv_inv_sub j (hneZ ρ hρ)]
  have hscale (ρ : ℂ) :
      (∑ j ∈ Finset.range (m + 1),
        ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j) * ((-1 : ℂ) ^ j / (j.factorial : ℂ)) *
          ((-1 : ℂ) ^ j * (j.factorial : ℂ) / (w - ρ) ^ (j + 1))) =
      (α : ℂ) * poissonTransform m ((α : ℂ) * (s - ρ)) := by
    unfold poissonTransform
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have harg : (2 : ℂ) + (α : ℂ) * (s - ρ) = (α : ℂ) * (w - ρ) := by
      dsimp [w]; push_cast; field_simp [hαc]; ring
    have hstep1 : ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j) * ((-1 : ℂ) ^ j / (j.factorial : ℂ)) *
        ((-1 : ℂ) ^ j * (j.factorial : ℂ) / (w - ρ) ^ (j + 1)) =
        (poissonCoeff m j : ℂ) / ((α : ℂ) ^ j * (w - ρ) ^ (j + 1)) := by
      have h1 : ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j) * ((-1 : ℂ) ^ j / (j.factorial : ℂ)) *
          ((-1 : ℂ) ^ j * (j.factorial : ℂ) / (w - ρ) ^ (j + 1)) =
          ((poissonCoeff m j : ℂ) * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (j.factorial : ℂ)) /
            (((α : ℂ) ^ j * (w - ρ) ^ (j + 1)) * (j.factorial : ℂ)) := by
        rw [div_mul_div_comm, div_mul_div_comm]
        congr 1 <;> ring
      rw [h1, hsign, mul_one]
      exact mul_div_mul_right _ _ hfac
    rw [hstep1, harg, mul_pow, pow_succ (α : ℂ) j]
    have hstep2 : (α : ℂ) * ((poissonCoeff m j : ℂ) / (((α : ℂ) ^ j * (α : ℂ)) * (w - ρ) ^ (j + 1))) =
        (poissonCoeff m j : ℂ) / ((α : ℂ) ^ j * (w - ρ) ^ (j + 1)) := by
      rw [show (α : ℂ) * ((poissonCoeff m j : ℂ) / (((α : ℂ) ^ j * (α : ℂ)) * (w - ρ) ^ (j + 1))) =
        ((poissonCoeff m j : ℂ) * (α : ℂ)) / (((α : ℂ) ^ j * (w - ρ) ^ (j + 1)) * (α : ℂ)) by ring]
      exact mul_div_mul_right _ _ hαc
    exact hstep2.symm
  have hdecomp : poissonPrimeTest m χ α s =
      principalFlag χ * (α : ℂ) * poissonTransform m ((α : ℂ) * (s - 1)) +
      (∑ j ∈ Finset.range (m + 1),
        ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j) * ((-1 : ℂ) ^ j / (j.factorial : ℂ)) *
          iteratedDeriv j G w) -
      (α : ℂ) * ∑ ρ ∈ Z, (analyticOrderNatAt (regularizedL χ) ρ : ℂ) *
        poissonTransform m ((α : ℂ) * (s - ρ)) := by
    unfold poissonPrimeTest
    simp_rw [show s + ((2 / α : ℝ) : ℂ) = w from rfl, hderiv_j,
      mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [← mul_sub, mul_assoc, ← hscale 1, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
    · rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ρ _
      rw [← mul_sub, ← mul_assoc, mul_comm (α : ℂ), mul_assoc, ← hscale ρ, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
  have hGsum_bound :
      ‖∑ j ∈ Finset.range (m + 1),
        ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j) * ((-1 : ℂ) ^ j / (j.factorial : ℂ)) *
          iteratedDeriv j G w‖ ≤ C * logHeight q γ * ((m + 1 : ℕ) : ℝ) := by
    have hdiff_cl : DiffContOnCl ℂ G (ball w (1 / 2 : ℝ)) :=
      (hGdiff.mono (by rw [closure_ball w (by norm_num)]; exact hcb_sub)).diffContOnCl
    have hcauchy (j : ℕ) : ‖iteratedDeriv j G w‖ ≤
        (j.factorial : ℝ) * (C * logHeight q γ) / (1 / 2 : ℝ) ^ j :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by norm_num) hdiff_cl
        (fun z hz => hGbound z (hcb_sub (sphere_subset_closedBall hz)))
    calc
      ‖∑ j ∈ Finset.range (m + 1),
          ((poissonCoeff m j : ℂ) / (α : ℂ) ^ j) * ((-1 : ℂ) ^ j / (j.factorial : ℂ)) *
            iteratedDeriv j G w‖
          ≤ ∑ j ∈ Finset.range (m + 1),
              ‖((poissonCoeff m j : ℂ) / (α : ℂ) ^ j) * ((-1 : ℂ) ^ j / (j.factorial : ℂ)) *
                iteratedDeriv j G w‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (m + 1),
            (C * logHeight q γ * poissonCoeff m 0) * ((1 / 2 : ℝ) ^ j) := by
            apply Finset.sum_le_sum
            intro j _
            rw [norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (poissonCoeff_nonneg m j), abs_of_pos hα,
              norm_neg, norm_one, one_pow, Complex.norm_natCast]
            have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
            have hpc : 0 ≤ poissonCoeff m j := poissonCoeff_nonneg m j
            have h1 := mul_le_mul_of_nonneg_left (hcauchy j)
              (show 0 ≤ poissonCoeff m j / α ^ j * (1 / (j.factorial : ℝ)) by positivity)
            have h2 : poissonCoeff m j / α ^ j * (1 / (j.factorial : ℝ)) *
                ((j.factorial : ℝ) * (C * logHeight q γ) / (1 / 2 : ℝ) ^ j) =
                (C * logHeight q γ) * (poissonCoeff m j * (2 / α) ^ j) := by
              have hhalf : (1 / 2 : ℝ) ^ j = 1 / (2 : ℝ) ^ j := by rw [div_pow, one_pow]
              have h2α : (2 / α) ^ j = (2 : ℝ) ^ j / α ^ j := div_pow 2 α j
              rw [hhalf, h2α]
              have hαp : α ^ j ≠ 0 := pow_ne_zero j hα.ne'
              have h2p : (2 : ℝ) ^ j ≠ 0 := by positivity
              field_simp [hfac, hαp, h2p]
            rw [h2] at h1
            have h3 : poissonCoeff m j * (2 / α) ^ j ≤ poissonCoeff m 0 * (1 / 2 : ℝ) ^ j := by
              have h4 : (2 : ℝ) ^ j * (2 / α) ^ j ≤ (1 / 2 : ℝ) ^ j := by
                rw [← mul_pow]
                apply pow_le_pow_left₀ (by positivity)
                rw [show (2 : ℝ) * (2 / α) = 4 / α by ring, div_le_iff₀ hα]
                linarith
              calc
                poissonCoeff m j * (2 / α) ^ j
                    ≤ ((2 : ℝ) ^ j * poissonCoeff m 0) * (2 / α) ^ j :=
                      mul_le_mul_of_nonneg_right (poissonCoeff_le m j) (by positivity)
                _ = poissonCoeff m 0 * ((2 : ℝ) ^ j * (2 / α) ^ j) := by ring
                _ ≤ poissonCoeff m 0 * (1 / 2 : ℝ) ^ j :=
                      mul_le_mul_of_nonneg_left h4 (poissonCoeff_nonneg m 0)
            exact h1.trans ((mul_le_mul_of_nonneg_left h3
              (mul_nonneg (by positivity) (zero_le_one.trans (logHeight_ge_one q γ)))).trans_eq (by ring))
      _ = (C * logHeight q γ * poissonCoeff m 0) * ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j := by
            rw [← Finset.mul_sum]
      _ ≤ (C * logHeight q γ * (((m + 1 : ℕ) : ℝ) / 2)) * 2 := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (poissonCoeff_zero_le m)
                (mul_nonneg (by positivity) (zero_le_one.trans (logHeight_ge_one q γ)))
            · have hgeom : (∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j) =
                  2 - 2 * (1 / 2 : ℝ) ^ (m + 1) := by
                have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (m + 1)
                rw [h]; ring
              have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
              linarith
            · exact Finset.sum_nonneg (fun _ _ => by positivity)
            · exact mul_nonneg (mul_nonneg (by positivity)
                (zero_le_one.trans (logHeight_ge_one q γ))) (by positivity)
      _ = C * logHeight q γ * ((m + 1 : ℕ) : ℝ) := by ring
  have hre := congrArg Complex.re hdecomp
  rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum] at hre
  have hsum_re : (∑ ρ ∈ Z, ((analyticOrderNatAt (regularizedL χ) ρ : ℂ) *
      poissonTransform m ((α : ℂ) * (s - ρ))).re) =
      ∑ ρ ∈ Z, (analyticOrderNatAt (regularizedL χ) ρ : ℝ) *
        (poissonTransform m ((α : ℂ) * (s - ρ))).re := by
    apply Finset.sum_congr rfl
    intro ρ _
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  rw [hsum_re] at hre
  have hGb := (Complex.re_le_norm _).trans hGsum_bound
  rw [Complex.re_sum] at hGb
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem deuring_heilbronn :
    ∃ c_DH c'_DH : ℝ, 0 < c_DH ∧ 0 < c'_DH ∧
      ∀ (q : ℕ) [NeZero q] (χ₁ χ₂ : DirichletCharacter ℂ q)
        (β₁ : ℝ) (ρ₀ : ℂ) (T : ℝ),
        χ₁ ≠ 1 → χ₁ ^ 2 = 1 →
        β₁ < 1 → regularizedL χ₁ (β₁ : ℂ) = 0 →
        regularizedL χ₂ ρ₀ = 0 →
        ¬(χ₂ = χ₁ ∧ ρ₀ = (β₁ : ℂ)) →
        0 ≤ T → |ρ₀.im| ≤ T →
          min (1 / 8 : ℝ)
            (c_DH / logHeight q T * Real.log (c'_DH / ((1 - β₁) * logHeight q T))) ≤ 1 - ρ₀.re := by
  obtain ⟨C_pf, hCpf, hPT⟩ := poissonPrimeTest_partial_fraction_bound
  obtain ⟨c_P, hcP, hcP16, hPage1, hPageSimple, hPageAll⟩ := page_no_principal_real_zero_with_siegel
  let M₀ : ℝ := 4000000 * (C_pf / c_P)
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  let A_L : ℝ := 2 * (3 + Real.log (1 + M₀) + 4)
  have hAL_ge : 14 ≤ A_L := by
    dsimp [A_L]
    have : 0 ≤ Real.log (1 + M₀) := Real.log_nonneg (by linarith)
    linarith
  have hAL_pos : 0 < A_L := by linarith
  let c'_DH : ℝ := c_P / (1000 * A_L)
  let c_DH : ℝ := 1 / (512 * C_pf * A_L * Real.log 2)
  have hc'DH : 0 < c'_DH := by dsimp [c'_DH]; positivity
  have hcDH : 0 < c_DH := by
    dsimp [c_DH]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  refine ⟨c_DH, c'_DH, hcDH, hc'DH, ?_⟩
  intro q _ χ₁ χ₂ β₁ ρ₀ T hχ1 hsq1 hβ1_lt hz1 hz0 hne0 hT0 hγ0
  have hL0_ge1 : 1 ≤ logHeight q T := logHeight_ge_one q T
  have hL0_pos : 0 < logHeight q T := zero_lt_one.trans_le hL0_ge1
  let L₀ : ℝ := logHeight q T
  have hρ0_lt1 : ρ₀.re < 1 := by
    by_contra! hge
    by_cases h1 : ρ₀.re = 1
    · have hne1 : ρ₀ ≠ 1 := fun he => regularizedL_ne_zero_at_one χ₂ (he ▸ hz0)
      by_cases hχ21 : χ₂ = 1
      · subst hχ21
        have hL : (1 : DirichletCharacter ℂ q).LFunction ρ₀ = 0 := by
          simp only [regularizedL, ite_true, LFunctionTrivChar₁, Function.update_of_ne hne1,
            mul_eq_zero] at hz0
          exact hz0.resolve_left (sub_ne_zero.mpr hne1)
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr hne1) hge hL
      · have hL : χ₂.LFunction ρ₀ = 0 := by simpa [regularizedL, hχ21] using hz0
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₂ (Or.inl hχ21) hge hL
    · exact regularizedL_ne_zero_right χ₂ (lt_of_le_of_ne hge (Ne.symm h1)) hz0
  -- Case 1: if `1 - ρ₀.re ≥ 1/8`, trivial.
  by_cases hbig0 : 1 / 8 ≤ 1 - ρ₀.re
  · exact (min_le_left _ _).trans hbig0
  push Not at hbig0
  -- Case 2: if `(1 - β₁) * L₀ ≥ c'_DH`, then `log (c'_DH / ((1 - β₁) * L₀)) ≤ 0`, trivial.
  by_cases hβ1_big : c'_DH ≤ (1 - β₁) * L₀
  · have hlog_le0 : Real.log (c'_DH / ((1 - β₁) * L₀)) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr hβ1_big)
    have hrhs_le0 : c_DH / L₀ * Real.log (c'_DH / ((1 - β₁) * L₀)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_le0
    exact (min_le_right _ _).trans (hrhs_le0.trans (by linarith))
  push Not at hβ1_big
  -- Now `1 - ρ₀.re < 1/8` and `(1 - β₁) * L₀ < c'_DH = c_P / (1000 * A_L)`.
  have hβ1_page : 1 - β₁ ≤ c_P / logHeight q 0 := by
    have h1 : 1 - β₁ < c_P / (1000 * A_L * L₀) := by
      dsimp [c'_DH] at hβ1_big
      rw [lt_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hβ1_big
      linarith
    have hL00 : logHeight q 0 ≤ L₀ := logHeight_mono_abs q (by simp [abs_nonneg])
    have h2 : c_P / (1000 * A_L * L₀) ≤ c_P / logHeight q 0 := by
      apply div_le_div_of_nonneg_left hcP.le (zero_lt_one.trans_le (logHeight_ge_one q 0))
      nlinarith [hAL_ge]
    exact h1.le.trans h2
  have hβ1_simple : analyticOrderNatAt (regularizedL χ₁) (β₁ : ℂ) = 1 :=
    hPageSimple q χ₁ β₁ hχ1 hsq1 hz1 hβ1_page
  -- Choose `m` from `L₀ * (1 - ρ₀.re)` BEFORE the descent (no circularity!).
  let m : ℕ := ⌈512 * C_pf * A_L * L₀ * (1 - ρ₀.re)⌉₊ + 1
  have hm_ge1 : 1 ≤ m := by dsimp [m]; omega
  have hm_ge : 512 * C_pf * A_L * L₀ * (1 - ρ₀.re) ≤ ((m + 1 : ℕ) : ℝ) := by
    have hc := Nat.le_ceil (512 * C_pf * A_L * L₀ * (1 - ρ₀.re))
    dsimp [m]; push_cast; linarith
  have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 64 * C_pf * A_L * L₀ + 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 512 * C_pf * A_L * L₀ * (1 - ρ₀.re) by
      have : 0 ≤ 1 - ρ₀.re := by linarith
      positivity)
    have h1 : 512 * C_pf * A_L * L₀ * (1 - ρ₀.re) ≤ 64 * C_pf * A_L * L₀ := by
      have hpos : 0 ≤ 512 * C_pf * A_L * L₀ := by positivity
      nlinarith
    dsimp [m]; push_cast; linarith
  have hm_le_lin : ((m + 1 : ℕ) : ℝ) ≤ 67 * C_pf * A_L * L₀ := by
    have h1 : 1 ≤ C_pf * A_L := by nlinarith [hCpf, hAL_ge]
    have h2 : 1 ≤ C_pf * A_L * L₀ := by nlinarith [h1, hL0_ge1]
    linarith
  -- Choose descent length `K`.
  let K : ℕ := ⌈11 * ((m + 1 : ℕ) : ℝ) * (100 * A_L * L₀ / c_P)⌉₊ + 1
  have hK_le : (K : ℝ) ≤ 100000 * (C_pf / c_P) * A_L ^ 2 * L₀ ^ 2 := by
    have harg0 : 0 ≤ 11 * ((m + 1 : ℕ) : ℝ) * (100 * A_L * L₀ / c_P) := by positivity
    have hceil := Nat.ceil_lt_add_one harg0
    have hprod : 11 * ((m + 1 : ℕ) : ℝ) * (100 * A_L * L₀ / c_P) ≤
        73700 * (C_pf / c_P) * A_L ^ 2 * L₀ ^ 2 := by
      calc
        11 * ((m + 1 : ℕ) : ℝ) * (100 * A_L * L₀ / c_P)
            ≤ 11 * (67 * C_pf * A_L * L₀) * (100 * A_L * L₀ / c_P) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le_lin (by norm_num)) (by positivity)
        _ = 73700 * (C_pf / c_P) * A_L ^ 2 * L₀ ^ 2 := by ring
    have hge1 : 1 ≤ (C_pf / c_P) * A_L ^ 2 * L₀ ^ 2 := by
      have h1 : 1 ≤ C_pf / c_P := (one_le_div hcP).mpr (by linarith)
      have h2 : 1 ≤ A_L ^ 2 := by nlinarith
      have h3 : 1 ≤ L₀ ^ 2 := by nlinarith
      have h12 : 1 ≤ (C_pf / c_P) * A_L ^ 2 := by nlinarith
      nlinarith
    dsimp [K]; push_cast at hceil hprod ⊢; nlinarith
  -- Bound `logHeight q (T + 2 * K + 2) ≤ A_L * L₀`.
  have hlogK : logHeight q (T + 2 * (K : ℝ) + 2) ≤ A_L * L₀ := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have harg_le : 2 * (q : ℝ) * (2 + |T + 2 * (K : ℝ) + 2|) ≤
        (2 * (q : ℝ) * (2 + |T|)) * ((1 + M₀ * A_L ^ 2) * L₀ ^ 2) := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg hT0]
      have h2K : 2 + (T + 2 * (K : ℝ) + 2) ≤ (2 + T) * ((1 + M₀ * A_L ^ 2) * L₀ ^ 2) := by
        have h1 : 2 + 2 * (K : ℝ) + 2 ≤ 2 * (1 + M₀ * A_L ^ 2) * L₀ ^ 2 - 2 := by
          have h1' : (K : ℝ) ≤ (1 / 40 : ℝ) * M₀ * A_L ^ 2 * L₀ ^ 2 := by
            dsimp [M₀]; linarith
          have hL2 : 1 ≤ L₀ ^ 2 := by nlinarith
          have hA2 : 1 ≤ A_L ^ 2 := by nlinarith
          have hM1 : 1 ≤ M₀ := by
            dsimp [M₀]
            have hcc : 1 ≤ C_pf / c_P := (one_le_div hcP).mpr (by linarith)
            nlinarith
          have hMA : 1 ≤ M₀ * A_L ^ 2 := by nlinarith
          have hMAL : 1 ≤ M₀ * A_L ^ 2 * L₀ ^ 2 := by nlinarith
          nlinarith
        have h2 : (1 : ℝ) ≤ (1 + M₀ * A_L ^ 2) * L₀ ^ 2 := by
          have : 1 ≤ L₀ ^ 2 := by nlinarith
          have : 0 ≤ M₀ * A_L ^ 2 := by positivity
          nlinarith
        nlinarith
      calc
        2 * (q : ℝ) * (2 + (T + 2 * (K : ℝ) + 2))
            ≤ 2 * (q : ℝ) * ((2 + T) * ((1 + M₀ * A_L ^ 2) * L₀ ^ 2)) :=
              mul_le_mul_of_nonneg_left h2K (by positivity)
        _ = 2 * (q : ℝ) * (2 + T) * ((1 + M₀ * A_L ^ 2) * L₀ ^ 2) := by ring
    have hlog_step : logHeight q (T + 2 * (K : ℝ) + 2) ≤
        L₀ + Real.log (1 + M₀ * A_L ^ 2) + 2 * Real.log L₀ := by
      unfold logHeight
      have hpos : 0 < 2 * (q : ℝ) * (2 + |T + 2 * (K : ℝ) + 2|) := by positivity
      have hle := Real.log_le_log hpos harg_le
      have hrhs : Real.log (2 * (q : ℝ) * (2 + |T|) * ((1 + M₀ * A_L ^ 2) * L₀ ^ 2)) =
          L₀ + Real.log (1 + M₀ * A_L ^ 2) + 2 * Real.log L₀ := by
        rw [Real.log_mul (show (2 * (q : ℝ) * (2 + |T|)) ≠ 0 by positivity)
            (show ((1 + M₀ * A_L ^ 2) * L₀ ^ 2) ≠ 0 by positivity),
          Real.log_mul (show (1 + M₀ * A_L ^ 2) ≠ 0 by positivity) (show L₀ ^ 2 ≠ 0 by positivity),
          Real.log_pow]
        dsimp [L₀, logHeight]; push_cast; ring
      linarith
    have hlogA : Real.log (1 + M₀ * A_L ^ 2) ≤ Real.log (1 + M₀) + 2 * Real.log A_L := by
      have h1 : 1 + M₀ * A_L ^ 2 ≤ (1 + M₀) * A_L ^ 2 := by nlinarith [hAL_ge]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
      simpa using h2
    have hlogAL_lin : 2 * Real.log A_L ≤ A_L / 4 + 4 := by
      -- `log (A_L / 8) ≤ A_L / 8 - 1`, so `2 * log A_L = 2 * log 8 + 2 * log (A_L / 8) ≤ 6 + A_L / 4 - 2 = A_L / 4 + 4`
      have h8 : Real.log 8 ≤ 3 := by
        have h1 : (8 : ℝ) ≤ Real.exp 3 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
          rw [← Real.exp_nat_mul] at h3
          norm_num at h3
          exact h3
        exact (Real.log_le_log (by norm_num) h1).trans (by rw [Real.log_exp])
      have hdiv : Real.log (A_L / 8) ≤ A_L / 8 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have heq : Real.log A_L = Real.log 8 + Real.log (A_L / 8) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        congr 1; ring
      linarith
    have hlogL0 : Real.log L₀ ≤ L₀ := (Real.log_le_sub_one_of_pos hL0_pos).trans (by linarith)
    have hsum_le : 1 + Real.log (1 + M₀) + (A_L / 4 + 4) + 2 ≤ A_L := by
      dsimp [A_L]
      have : 0 ≤ Real.log (1 + M₀) := Real.log_nonneg (by linarith)
      linarith
    have hconst_le : L₀ + Real.log (1 + M₀ * A_L ^ 2) + 2 * Real.log L₀ ≤
        (1 + Real.log (1 + M₀) + (A_L / 4 + 4) + 2) * L₀ := by
      have h0 : 0 ≤ Real.log (1 + M₀) + (A_L / 4 + 4) := by
        have : 0 ≤ Real.log (1 + M₀) := Real.log_nonneg (by linarith)
        linarith
      nlinarith [hlogA, hlogAL_lin, hlogL0, hL0_ge1]
    exact hlog_step.trans (hconst_le.trans (mul_le_mul_of_nonneg_right hsum_le hL0_pos.le))
  -- Build the finite set of zeros of `F_chars = {1, χ₁, χ₂, χ₁ * χ₂}` in height `≤ H` excluding `(χ₁, β₁)`.
  let F_chars : Finset (DirichletCharacter ℂ q) := {1, χ₁, χ₂, χ₁ * χ₂}
  have hF_closed (ψ : DirichletCharacter ℂ q) (hψ : ψ ∈ F_chars) :
      ψ ∈ F_chars ∧ χ₁ * ψ ∈ F_chars := by
    refine ⟨hψ, ?_⟩
    simp only [F_chars, Finset.mem_insert, Finset.mem_singleton] at hψ ⊢
    rcases hψ with rfl | rfl | rfl | rfl
    · right; left; simp
    · left; rw [← pow_two, hsq1]
    · right; right; right; rfl
    · right; right; left; rw [← mul_assoc, ← pow_two, hsq1, one_mul]
  have exists_zero_finset (H : ℝ) (hH : 0 ≤ H) :
      ∃ S : Finset (DirichletCharacter ℂ q × ℂ),
        ∀ p : DirichletCharacter ℂ q × ℂ, p ∈ S ↔
          p.1 ∈ F_chars ∧ 1 / 2 ≤ p.2.re ∧ p.2.re ≤ 1 ∧ |p.2.im| ≤ H ∧
            regularizedL p.1 p.2 = 0 ∧ ¬(p.1 = χ₁ ∧ p.2 = (β₁ : ℂ)) := by
    let N : ℕ := ⌈H⌉₊
    have hexZ (ψ : DirichletCharacter ℂ q) (k : ℕ) :
        ∃ Z : Finset ℂ, ∀ ρ : ℂ, ρ ∈ Z ↔
          ρ ∈ closedBall (⟨2, (k : ℝ) - (N : ℝ)⟩ : ℂ) (33 / 20 : ℝ) ∧ regularizedL ψ ρ = 0 := by
      obtain ⟨Z, hZ, _⟩ := hPT 0 q ψ (7 / 8) ((k : ℝ) - (N : ℝ)) le_rfl (by norm_num)
      exact ⟨Z, hZ⟩
    choose Zfun hZfun using hexZ
    let raw : Finset (DirichletCharacter ℂ q × ℂ) :=
      F_chars.biUnion fun ψ =>
        (Finset.range (2 * N + 1)).biUnion fun k =>
          (Zfun ψ k).image fun ρ => (ψ, ρ)
    let S := raw.filter fun p =>
      1 / 2 ≤ p.2.re ∧ p.2.re ≤ 1 ∧ |p.2.im| ≤ H ∧ ¬(p.1 = χ₁ ∧ p.2 = (β₁ : ℂ))
    refine ⟨S, fun p => ?_⟩
    simp only [S, raw, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨ψ, hψ, k, _, ρ, hρ, rfl⟩, hre1, hre2, him, hne⟩
      exact ⟨hψ, hre1, hre2, him, ((hZfun ψ k ρ).mp hρ).2, hne⟩
    · rintro ⟨hψ, hre1, hre2, him, hz, hne⟩
      refine ⟨⟨p.1, hψ, ?_⟩, hre1, hre2, him, hne⟩
      let t : ℤ := round p.2.im
      have ht_dist : |p.2.im - (t : ℝ)| ≤ 1 / 2 := abs_sub_round p.2.im
      have hHleN : H ≤ (N : ℝ) := Nat.le_ceil H
      have ht_le : |t| ≤ (N : ℤ) := by
        have h1 : |(t : ℝ)| ≤ (N : ℝ) + 1 / 2 := by
          have := abs_sub_le (t : ℝ) p.2.im 0
          rw [abs_sub_comm (t : ℝ) p.2.im, sub_zero, sub_zero] at this
          linarith
        have h2 : (|t| : ℝ) ≤ (N : ℝ) + 1 / 2 := by exact_mod_cast h1
        have h3 : |t| < (N : ℤ) + 1 := by
          have : (|t| : ℝ) < ((N + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      have ht_bounds : -(N : ℤ) ≤ t ∧ t ≤ (N : ℤ) := abs_le.mp ht_le
      let k : ℕ := (t + (N : ℤ)).toNat
      have hk_lt : k < 2 * N + 1 := by omega
      have hk_eq : (k : ℝ) - (N : ℝ) = (t : ℝ) := by
        have hkZ : (k : ℤ) = t + (N : ℤ) := Int.toNat_of_nonneg (by omega)
        have : (k : ℝ) = (t : ℝ) + (N : ℝ) := by exact_mod_cast hkZ
        linarith
      refine ⟨k, hk_lt, p.2, ?_, rfl⟩
      apply (hZfun p.1 k p.2).mpr
      refine ⟨?_, hz⟩
      rw [mem_closedBall, dist_eq_norm]
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 33 / 20)).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, hk_eq]
      have h1 : (p.2.re - 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
      have h2 : (p.2.im - (t : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) ht_dist 2
        simpa [sq_abs] using this
      nlinarith
  -- Construct `S(k)` for `k = 0, ..., K` at heights `T + 2 * k`, and maximize `p.2.re`.
  choose Sfun hSfun using fun k : ℕ =>
    exists_zero_finset (T + 2 * (k : ℝ)) (by positivity)
  have hS_nonempty (k : ℕ) : (Sfun k).Nonempty := by
    refine ⟨(χ₂, ρ₀), (hSfun k (χ₂, ρ₀)).mpr ?_⟩
    refine ⟨by simp [F_chars], by linarith, hρ0_lt1.le, ?_, hz0, hne0⟩
    have : 0 ≤ 2 * (k : ℝ) := by positivity
    linarith
  have hS_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : Sfun k₁ ⊆ Sfun k₂ := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (hSfun k₁ p).mp hp
    refine (hSfun k₂ p).mpr ⟨h1, h2, h3, ?_, h5, h6⟩
    have : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
    linarith
  let βfun (k : ℕ) : ℝ :=
    ((Sfun k).exists_max_image (fun p => p.2.re) (hS_nonempty k)).choose.2.re
  have hβfun_mem (k : ℕ) :
      ((Sfun k).exists_max_image (fun p => p.2.re) (hS_nonempty k)).choose ∈ Sfun k :=
    ((Sfun k).exists_max_image (fun p => p.2.re) (hS_nonempty k)).choose_spec.1
  have hβfun_max (k : ℕ) :
      ∀ p ∈ Sfun k, p.2.re ≤ βfun k :=
    ((Sfun k).exists_max_image (fun p => p.2.re) (hS_nonempty k)).choose_spec.2
  have hβfun_ge_ρ0 (k : ℕ) : ρ₀.re ≤ βfun k :=
    hβfun_max k (χ₂, ρ₀) ((hSfun k (χ₂, ρ₀)).mpr ⟨by simp [F_chars], by linarith, hρ0_lt1.le,
      by linarith [show 0 ≤ 2 * (k : ℝ) by positivity], hz0, hne0⟩)
  -- Every zero in `Sfun K` obeys Page's zero-free region `c_P / (A_L * L₀) ≤ 1 - p.2.re`.
  have hβK_page : c_P / (A_L * L₀) ≤ 1 - βfun K := by
    let pK := ((Sfun K).exists_max_image (fun p => p.2.re) (hS_nonempty K)).choose
    obtain ⟨_, _, _, himK, hzK, hneK⟩ := (hSfun K pK).mp (hβfun_mem K)
    have hp := hPageAll q χ₁ pK.1 β₁ pK.2 hχ1 hsq1 hz1 hβ1_page hzK hneK
    have hlog_le : logHeight q pK.2.im ≤ A_L * L₀ :=
      (logHeight_mono_abs q (by rw [abs_of_nonneg (by positivity : 0 ≤ T + 2 * (K : ℝ) + 2)]; linarith)).trans hlogK
    exact (div_le_div_of_nonneg_left hcP.le
      (zero_lt_one.trans_le (logHeight_ge_one q pK.2.im)) hlog_le).trans hp
  -- Descent: find `k < K` with `1 - βfun (k + 1) ≥ (1 - 1 / (11 * (m + 1))) * (1 - βfun k)`.
  have hexists_k : ∃ k < K,
      (1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) * (1 - βfun k) ≤ 1 - βfun (k + 1) := by
    by_contra! hall
    have hpow_step : ∀ j ≤ K,
        1 - βfun j ≤ (1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) ^ j * (1 - βfun 0) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep := hall j (Nat.lt_of_succ_le hj)
        have h10 : 0 ≤ 1 - 1 / (11 * ((m + 1 : ℕ) : ℝ)) := by
          have : (1 : ℝ) ≤ 11 * ((m + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
            linarith
          have := div_le_one_of_le₀ this (by positivity)
          linarith
        calc
          1 - βfun (j + 1) ≤ (1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) * (1 - βfun j) := hstep.le
          _ ≤ (1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) *
                ((1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) ^ j * (1 - βfun 0)) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) h10
          _ = (1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) ^ (j + 1) * (1 - βfun 0) := by
              rw [pow_succ']; ring
    have hK_bound := hpow_step K le_rfl
    have hexp_le : (1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) ^ K ≤
        Real.exp (-(K : ℝ) / (11 * ((m + 1 : ℕ) : ℝ))) := by
      have h1 : 1 - 1 / (11 * ((m + 1 : ℕ) : ℝ)) ≤ Real.exp (-(1 / (11 * ((m + 1 : ℕ) : ℝ)))) := by
        linarith [Real.add_one_le_exp (-(1 / (11 * ((m + 1 : ℕ) : ℝ))))]
      have h10 : 0 ≤ 1 - 1 / (11 * ((m + 1 : ℕ) : ℝ)) := by
        have : (1 : ℝ) ≤ 11 * ((m + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          linarith
        linarith [div_le_one_of_le₀ this (by positivity)]
      calc
        (1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) ^ K
            ≤ (Real.exp (-(1 / (11 * ((m + 1 : ℕ) : ℝ))))) ^ K := pow_le_pow_left₀ h10 h1 K
        _ = Real.exp (-(K : ℝ) / (11 * ((m + 1 : ℕ) : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
    have hK_big : 100 * A_L * L₀ / c_P ≤ (K : ℝ) / (11 * ((m + 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hceil := Nat.le_ceil (11 * ((m + 1 : ℕ) : ℝ) * (100 * A_L * L₀ / c_P))
      dsimp [K]; push_cast at hceil ⊢; linarith
    have hexp_small : Real.exp (-(K : ℝ) / (11 * ((m + 1 : ℕ) : ℝ))) < c_P / (A_L * L₀) := by
      have h1 : Real.exp (-(K : ℝ) / (11 * ((m + 1 : ℕ) : ℝ))) ≤
          Real.exp (-(100 * A_L * L₀ / c_P)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]; linarith
      have h2 : 100 * A_L * L₀ / c_P < Real.exp (100 * A_L * L₀ / c_P) := by
        linarith [Real.add_one_le_exp (100 * A_L * L₀ / c_P)]
      have h3 : Real.exp (-(100 * A_L * L₀ / c_P)) < c_P / (100 * A_L * L₀) := by
        rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
        have := mul_lt_mul_of_pos_left h2 (show 0 < c_P / (100 * A_L * L₀) by positivity)
        have he : c_P / (100 * A_L * L₀) * (100 * A_L * L₀ / c_P) = 1 := by
          have hL0' : L₀ ≠ 0 := hL0_pos.ne'
          field_simp [hcP.ne', hAL_pos.ne', hL0']
        linarith
      have h4 : c_P / (100 * A_L * L₀) < c_P / (A_L * L₀) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hpos : 0 < c_P * (A_L * L₀) := by positivity
        nlinarith
      exact h1.trans_lt (h3.trans h4)
    have h1β0 : 1 - βfun 0 ≤ 1 := by
      have := hβfun_ge_ρ0 0
      linarith
    have hcontra : 1 - βfun K < c_P / (A_L * L₀) := by
      calc
        1 - βfun K ≤ (1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) ^ K * (1 - βfun 0) := hK_bound
        _ ≤ (1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) ^ K * 1 :=
          mul_le_mul_of_nonneg_left h1β0 (pow_nonneg (by
            have : (1 : ℝ) ≤ 11 * ((m + 1 : ℕ) : ℝ) := by
              have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
              linarith
            linarith [div_le_one_of_le₀ this (by positivity)]) K)
        _ ≤ Real.exp (-(K : ℝ) / (11 * ((m + 1 : ℕ) : ℝ))) := by rw [mul_one]; exact hexp_le
        _ < c_P / (A_L * L₀) := hexp_small
    linarith
  obtain ⟨k, hkK, hdesc⟩ := hexists_k
  -- Apply the Poisson-tail kernel at `σ^* = βfun (k + 1)` and `p_k = (ψ₀, ρ_k)` maximizing `Sfun k`.
  let p_k := ((Sfun k).exists_max_image (fun p => p.2.re) (hS_nonempty k)).choose
  let ψ₀ : DirichletCharacter ℂ q := p_k.1
  let ρ_k : ℂ := p_k.2
  let γ : ℝ := ρ_k.im
  let σ : ℝ := βfun (k + 1)
  have hpk_mem : p_k ∈ Sfun k := hβfun_mem k
  obtain ⟨hψ0_in, hρk_half, hρk_le1, hγ_le, hz_ρk, hne_ρk⟩ := (hSfun k p_k).mp hpk_mem
  have hρk_le_σ : ρ_k.re ≤ σ := hβfun_max (k + 1) p_k (hS_mono (Nat.le_succ k) hpk_mem)
  have hσ_ge_ρ0 : ρ₀.re ≤ σ := hβfun_ge_ρ0 (k + 1)
  have hσ_ge_78 : 7 / 8 ≤ σ := by linarith
  have hσ_lt1 : σ < 1 := by
    have hmemK : ((Sfun (k + 1)).exists_max_image (fun p => p.2.re) (hS_nonempty (k + 1))).choose ∈ Sfun K :=
      hS_mono (Nat.succ_le_of_lt hkK) (hβfun_mem (k + 1))
    have hle := hβfun_max K _ hmemK
    have hpos : 0 < c_P / (A_L * L₀) := by positivity
    linarith [hβK_page]
  let δ : ℝ := 1 - σ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le_ρ0 : δ ≤ 1 - ρ₀.re := by dsimp [δ]; linarith
  have hδ_ge_page : c_P / (A_L * L₀) ≤ δ := by
    have hmemK : ((Sfun (k + 1)).exists_max_image (fun p => p.2.re) (hS_nonempty (k + 1))).choose ∈ Sfun K :=
      hS_mono (Nat.succ_le_of_lt hkK) (hβfun_mem (k + 1))
    have hle := hβfun_max K _ hmemK
    dsimp [δ, σ]
    linarith [hβK_page]
  let α : ℝ := 1 / δ
  have hα_pos : 0 < α := by dsimp [α]; positivity
  -- Check `logHeight q 0 ≤ A_L * L₀` and `logHeight q γ ≤ A_L * L₀`.
  have hlogγ : logHeight q γ ≤ A_L * L₀ := by
    have hγ_K : |γ| ≤ T + 2 * (K : ℝ) + 2 := by
      have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK.le
      linarith
    exact (logHeight_mono_abs q (by rw [abs_of_nonneg (by positivity : 0 ≤ T + 2 * (K : ℝ) + 2)]; exact hγ_K)).trans hlogK
  have hlog0 : logHeight q 0 ≤ A_L * L₀ :=
    (logHeight_mono_abs q (by simp [abs_nonneg])).trans hlogγ
  -- Every zero `ρ ≠ β₁` of any `ψ ∈ F_chars` in `closedBall ⟨2, 0⟩ (33/20)` or `closedBall ⟨2, γ⟩ (33/20)` has `ρ.re ≤ σ`!
  have hdom_zero (ψ : DirichletCharacter ℂ q) (hψ : ψ ∈ F_chars) (t_c : ℝ)
      (ht_c : |t_c| ≤ T + 2 * (k : ℝ)) (ρ : ℂ)
      (hball : ρ ∈ closedBall (⟨2, t_c⟩ : ℂ) (33 / 20 : ℝ))
      (hzρ : regularizedL ψ ρ = 0) (hneβ1 : ¬(ψ = χ₁ ∧ ρ = (β₁ : ℂ))) :
      ρ.re ≤ σ := by
    by_cases hhalf : ρ.re < 1 / 2
    · linarith
    push Not at hhalf
    have hre1 : ρ.re ≤ 1 := by
      by_contra! hgt; exact regularizedL_ne_zero_right ψ hgt hzρ
    have him : |ρ.im| ≤ T + 2 * ((k + 1 : ℕ) : ℝ) := by
      have hd := (Complex.abs_im_le_norm (ρ - ⟨2, t_c⟩)).trans (mem_closedBall_iff_norm.mp hball)
      simp only [sub_im] at hd
      have htri := abs_sub_le ρ.im t_c 0
      simp only [sub_zero] at htri
      push_cast; linarith
    exact hβfun_max (k + 1) (ψ, ρ) ((hSfun (k + 1) (ψ, ρ)).mpr ⟨hψ, hhalf, hre1, him, hzρ, hneβ1⟩)
  -- Apply `poissonPrimeTest_partial_fraction_bound` to the 4 terms `1, χ₁` at `(σ, 0)` and `ψ₀, χ₁ * ψ₀` at `(σ, γ)`.
  obtain ⟨Z0, hZ0, hB0⟩ := hPT m q 1 σ 0 hσ_ge_78 hσ_lt1
  obtain ⟨Z1, hZ1, hB1⟩ := hPT m q χ₁ σ 0 hσ_ge_78 hσ_lt1
  obtain ⟨Z2, hZ2, hB2⟩ := hPT m q ψ₀ σ γ hσ_ge_78 hσ_lt1
  obtain ⟨Z3, hZ3, hB3⟩ := hPT m q (χ₁ * ψ₀) σ γ hσ_ge_78 hσ_lt1
  change (poissonPrimeTest m 1 α (⟨σ, 0⟩ : ℂ)).re ≤
    (principalFlag (1 : DirichletCharacter ℂ q) * (α : ℂ) *
      poissonTransform m ((α : ℂ) * ((⟨σ, 0⟩ : ℂ) - 1))).re +
    C_pf * logHeight q 0 * ((m + 1 : ℕ) : ℝ) -
    α * ∑ ρ ∈ Z0, (analyticOrderNatAt (regularizedL 1) ρ : ℝ) *
      (poissonTransform m ((α : ℂ) * ((⟨σ, 0⟩ : ℂ) - ρ))).re at hB0
  change (poissonPrimeTest m χ₁ α (⟨σ, 0⟩ : ℂ)).re ≤
    (principalFlag χ₁ * (α : ℂ) *
      poissonTransform m ((α : ℂ) * ((⟨σ, 0⟩ : ℂ) - 1))).re +
    C_pf * logHeight q 0 * ((m + 1 : ℕ) : ℝ) -
    α * ∑ ρ ∈ Z1, (analyticOrderNatAt (regularizedL χ₁) ρ : ℝ) *
      (poissonTransform m ((α : ℂ) * ((⟨σ, 0⟩ : ℂ) - ρ))).re at hB1
  change (poissonPrimeTest m ψ₀ α (⟨σ, γ⟩ : ℂ)).re ≤
    (principalFlag ψ₀ * (α : ℂ) *
      poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re +
    C_pf * logHeight q γ * ((m + 1 : ℕ) : ℝ) -
    α * ∑ ρ ∈ Z2, (analyticOrderNatAt (regularizedL ψ₀) ρ : ℝ) *
      (poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - ρ))).re at hB2
  change (poissonPrimeTest m (χ₁ * ψ₀) α (⟨σ, γ⟩ : ℂ)).re ≤
    (principalFlag (χ₁ * ψ₀) * (α : ℂ) *
      poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re +
    C_pf * logHeight q γ * ((m + 1 : ℕ) : ℝ) -
    α * ∑ ρ ∈ Z3, (analyticOrderNatAt (regularizedL (χ₁ * ψ₀)) ρ : ℝ) *
      (poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - ρ))).re at hB3
  -- Bound the 4-term sum from below by `0`.
  have hpos4 := poissonPrimeTest_quad_four_nonneg m hsq1 ψ₀ (σ := σ) (γ := γ) hα_pos
    (by dsimp [α, δ]; have hdiv : 2 / (1 / (1 - σ)) = 2 * (1 - σ) := by field_simp [hδ_pos.ne']
        linarith)
  have hσ0C : (σ : ℂ) = (⟨σ, 0⟩ : ℂ) := by apply Complex.ext <;> simp
  rw [hσ0C] at hpos4
  -- Helper: dropping all zeros `ρ` with `ρ.re ≤ σ` from `-α * ∑` only increases RHS!
  have hdrop (ψ : DirichletCharacter ℂ q) (hψ : ψ ∈ F_chars) (t_c : ℝ)
      (ht_c : |t_c| ≤ T + 2 * (k : ℝ)) (Z : Finset ℂ)
      (hZ : ∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ closedBall (⟨2, t_c⟩ : ℂ) (33 / 20 : ℝ) ∧ regularizedL ψ ρ = 0)
      (U : Finset ℂ) (hUZ : U ⊆ Z)
      (hU_ex : ∀ ρ ∈ Z, ρ ∉ U → ¬(ψ = χ₁ ∧ ρ = (β₁ : ℂ))) :
      (∑ ρ ∈ U, (analyticOrderNatAt (regularizedL ψ) ρ : ℝ) *
          (poissonTransform m ((α : ℂ) * ((⟨σ, t_c⟩ : ℂ) - ρ))).re) ≤
      ∑ ρ ∈ Z, (analyticOrderNatAt (regularizedL ψ) ρ : ℝ) *
        (poissonTransform m ((α : ℂ) * ((⟨σ, t_c⟩ : ℂ) - ρ))).re := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hUZ
    intro ρ hρ hρU
    have hre_le := hdom_zero ψ hψ t_c ht_c ρ ((hZ ρ).mp hρ).1 ((hZ ρ).mp hρ).2 (hU_ex ρ hρ hρU)
    apply mul_nonneg (Nat.cast_nonneg _)
    apply poissonTransform_re_nonneg
    rw [Complex.re_ofReal_mul, Complex.sub_re]
    exact mul_nonneg hα_pos.le (by linarith)
  -- Check `β₁ ∈ Z1` and `ρ_k ∈ Z2`.
  have hβ1_in_ball0 : (β₁ : ℂ) ∈ closedBall (⟨2, 0⟩ : ℂ) (33 / 20 : ℝ) := by
    rw [mem_closedBall, dist_eq_norm]
    have he : (β₁ : ℂ) - (⟨2, 0⟩ : ℂ) = ((β₁ - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have : 1 - β₁ ≤ 1 / 16 := hβ1_page.trans
      ((div_le_self hcP.le (logHeight_ge_one q 0)).trans hcP16)
    linarith
  have hβ1_Z1 : (β₁ : ℂ) ∈ Z1 := (hZ1 _).mpr ⟨hβ1_in_ball0, hz1⟩
  have hρk_Z2 : ρ_k ∈ Z2 := by
    apply (hZ2 ρ_k).mpr
    refine ⟨?_, hz_ρk⟩
    rw [mem_closedBall, dist_eq_norm]
    have he : ρ_k - (⟨2, γ⟩ : ℂ) = ((ρ_k.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [γ]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  -- Step A: Bound `(1) + (χ₁)` at `(σ, 0)`!
  let D_def : ℝ := (1 - β₁) / δ * (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ m)
  have hD_def0 : 0 ≤ D_def := by dsimp [D_def]; positivity
  have hpair0 :
      (poissonPrimeTest m (1 : DirichletCharacter ℂ q) α (⟨σ, 0⟩ : ℂ)).re +
        (poissonPrimeTest m χ₁ α (⟨σ, 0⟩ : ℂ)).re ≤
        α * D_def + 2 * C_pf * A_L * L₀ * ((m + 1 : ℕ) : ℝ) := by
    have hd0 := hdrop (1 : DirichletCharacter ℂ q) (by simp [F_chars]) 0 (by simp; positivity) Z0 hZ0 ∅ (Finset.empty_subset _)
      (fun _ _ _ h => hχ1 h.1.symm)
    have hd1 := hdrop χ₁ (by simp [F_chars]) 0 (by simp; positivity) Z1 hZ1 {(β₁ : ℂ)}
      (Finset.singleton_subset_iff.mpr hβ1_Z1)
      (fun ρ _ hnot h => hnot (Finset.mem_singleton.mpr h.2))
    simp only [Finset.sum_empty, Finset.sum_singleton, hβ1_simple, Nat.cast_one, one_mul] at hd0 hd1
    have hpf0 : (principalFlag (1 : DirichletCharacter ℂ q) * (α : ℂ) *
        poissonTransform m ((α : ℂ) * ((⟨σ, 0⟩ : ℂ) - 1))).re =
        α * (poissonTransform m (-1 : ℂ)).re := by
      have harg0 : (α : ℂ) * ((⟨σ, 0⟩ : ℂ) - 1) = (-1 : ℂ) := by
        rw [← hσ0C, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        exact_mod_cast (show α * (σ - 1) = -1 by dsimp [α, δ]; field_simp [hδ_pos.ne']; ring)
      rw [harg0]
      simp [principalFlag, Complex.re_ofReal_mul]
    have hpf1 : (principalFlag χ₁ * (α : ℂ) *
        poissonTransform m ((α : ℂ) * ((⟨σ, 0⟩ : ℂ) - 1))).re = 0 := by
      simp [principalFlag, hχ1]
    have harg1 : (α : ℂ) * ((⟨σ, 0⟩ : ℂ) - (β₁ : ℂ)) = (-1 : ℂ) + (((1 - β₁) / δ : ℝ) : ℂ) := by
      rw [← hσ0C, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_neg, ← Complex.ofReal_add]
      exact_mod_cast (show α * (σ - β₁) = -1 + (1 - β₁) / δ by
        dsimp [α, δ]; field_simp [hδ_pos.ne']; ring)
    have hdef0 : (poissonTransform m (-1 : ℂ)).re -
        (poissonTransform m ((α : ℂ) * ((⟨σ, 0⟩ : ℂ) - (β₁ : ℂ)))).re ≤ D_def := by
      rw [harg1, ← Complex.sub_re]
      exact poissonTransform_defect_le m (z := (-1 : ℂ)) (by simp) (by positivity)
    have hL_le : C_pf * logHeight q 0 * ((m + 1 : ℕ) : ℝ) ≤
        C_pf * A_L * L₀ * ((m + 1 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog0 (by positivity : 0 ≤ C_pf)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ))
      linarith only [h2]
    rw [hpf0] at hB0
    rw [hpf1, zero_add] at hB1
    have hαd0 := mul_le_mul_of_nonneg_left hd0 hα_pos.le
    have hαd1 := mul_le_mul_of_nonneg_left hd1 hα_pos.le
    have hαdef := mul_le_mul_of_nonneg_left hdef0 hα_pos.le
    rw [mul_sub] at hαdef
    linarith only [hB0, hB1, hL_le, hαd0, hαd1, hαdef]
  -- Step B: Bound the runner-up zero `ρ_k` contribution in `Z2`!
  have hrun_ge : (((m + 1 : ℕ) : ℝ) ^ 2) / 32 ≤
      (analyticOrderNatAt (regularizedL ψ₀) ρ_k : ℝ) *
        (poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - ρ_k))).re := by
    have hord : (1 : ℝ) ≤ analyticOrderNatAt (regularizedL ψ₀) ρ_k := by
      exact_mod_cast (regularizedL_analyticOrderNatAt_pos_iff ψ₀ ρ_k).mpr hz_ρk
    let x : ℝ := α * (σ - ρ_k.re)
    have harg : (α : ℂ) * ((⟨σ, γ⟩ : ℂ) - ρ_k) = (x : ℂ) := by
      apply Complex.ext <;> simp [x, γ]
    have hx0 : 0 ≤ x := mul_nonneg hα_pos.le (by linarith)
    have hx_le : x ≤ 1 / (10 * ((m + 1 : ℕ) : ℝ)) := by
      dsimp [x, α, δ]
      have h1 : σ - ρ_k.re = (1 - βfun k) - δ := by dsimp [δ, βfun, ρ_k, p_k]; ring
      rw [h1, one_div_mul_eq_div, div_le_div_iff₀ hδ_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hdesc (show (0 : ℝ) ≤ 11 * ((m + 1 : ℕ) : ℝ) by positivity)
      have hcancel : 11 * ((m + 1 : ℕ) : ℝ) * ((1 - 1 / (11 * ((m + 1 : ℕ) : ℝ))) * (1 - βfun k)) =
          (11 * ((m + 1 : ℕ) : ℝ) - 1) * (1 - βfun k) := by
        have hne : (11 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [hne]
      rw [hcancel] at hmul
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hdiff0 : 0 ≤ (1 - βfun k) - δ := by linarith
      have hkey : (11 * ((m + 1 : ℕ) : ℝ) - 1) * ((1 - βfun k) - δ) ≤ δ := by
        dsimp [δ, σ] at hmul ⊢; linarith only [hmul]
      have hm_sub : 10 * ((m + 1 : ℕ) : ℝ) ≤ 11 * ((m + 1 : ℕ) : ℝ) - 1 := by linarith only [hm1]
      have hpos_mul := mul_le_mul_of_nonneg_right hm_sub hdiff0
      dsimp [δ, σ] at hpos_mul hkey ⊢
      linarith only [hpos_mul, hkey]
    rw [harg]
    exact (one_mul _).symm.trans_le
      (mul_le_mul hord (poissonTransform_real_lower m hx0 hx_le) (by positivity) (by linarith))
  -- Step C: Bound `(ψ₀) + (χ₁ * ψ₀)` at `(σ, γ)` across the 3 cases (`ψ₀ = 1`, `ψ₀ = χ₁`, other)!
  have hpairγ :
      (poissonPrimeTest m ψ₀ α (⟨σ, γ⟩ : ℂ)).re + (poissonPrimeTest m (χ₁ * ψ₀) α (⟨σ, γ⟩ : ℂ)).re ≤
        α * D_def - α * ((((m + 1 : ℕ) : ℝ) ^ 2) / 32) +
          (2 * C_pf + 2) * A_L * L₀ * ((m + 1 : ℕ) : ℝ) := by
    have hL_le : C_pf * logHeight q γ * ((m + 1 : ℕ) : ℝ) ≤
        C_pf * A_L * L₀ * ((m + 1 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlogγ (by positivity : 0 ≤ C_pf)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ))
      linarith only [h2]
    have hchi_in : χ₁ * ψ₀ ∈ F_chars := (hF_closed ψ₀ hψ0_in).2
    -- Helper: if `(β₁ : ℂ) ∉ closedBall ⟨2, γ⟩ (33/20)`, then `|γ| > 1` so `|α * F(α * (s - 1))| ≤ (m + 1)`.
    have hfar_pole (hnot : (β₁ : ℂ) ∉ closedBall (⟨2, γ⟩ : ℂ) (33 / 20 : ℝ)) :
        (α * (poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re) ≤ ((m + 1 : ℕ) : ℝ) := by
      have hγ1 : 1 ≤ |γ| := by
        by_contra! hlt
        apply hnot
        rw [mem_closedBall, dist_eq_norm]
        apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 33 / 20)).mp
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_sq]
        have hβ1_lo : 1 - β₁ ≤ 1 / 16 := hβ1_page.trans
          ((div_le_self hcP.le (logHeight_ge_one q 0)).trans hcP16)
        have h1 : (β₁ - 2) ^ 2 ≤ (17 / 16 : ℝ) ^ 2 := by nlinarith
        have h2 : γ ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg γ) hlt.le 2
          simpa [sq_abs] using this
        nlinarith
      have hnorm_arg : α ≤ ‖(2 : ℂ) + (α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1)‖ := by
        have him : ((2 : ℂ) + (α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1)).im = α * γ := by simp
        calc
          α = α * 1 := (mul_one α).symm
          _ ≤ α * |γ| := mul_le_mul_of_nonneg_left hγ1 hα_pos.le
          _ = |α * γ| := by rw [abs_mul, abs_of_pos hα_pos]
          _ = |((2 : ℂ) + (α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1)).im| := by rw [him]
          _ ≤ ‖(2 : ℂ) + (α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1)‖ := Complex.abs_im_le_norm _
      have hα8 : 8 ≤ α := by
        dsimp [α, δ]; rw [le_div_iff₀ hδ_pos]; linarith
      calc
        α * (poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re
            ≤ α * ‖poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))‖ :=
              mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hα_pos.le
        _ ≤ α * ∑ j ∈ Finset.range (m + 1), poissonCoeff m j / α ^ (j + 1) := by
              apply mul_le_mul_of_nonneg_left _ hα_pos.le
              unfold poissonTransform
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (poissonCoeff_nonneg m j)]
              exact div_le_div_of_nonneg_left (poissonCoeff_nonneg m j) (pow_pos hα_pos _)
                (pow_le_pow_left₀ hα_pos.le hnorm_arg _)
        _ ≤ ∑ j ∈ Finset.range (m + 1), poissonCoeff m 0 * (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum; intro j _
              have h1 : α * (poissonCoeff m j / α ^ (j + 1)) = poissonCoeff m j / α ^ j := by
                rw [pow_succ']; field_simp [hα_pos.ne']
              rw [h1]
              calc
                poissonCoeff m j / α ^ j ≤ ((2 : ℝ) ^ j * poissonCoeff m 0) / α ^ j :=
                  div_le_div_of_nonneg_right (poissonCoeff_le m j) (by positivity)
                _ = poissonCoeff m 0 * (2 / α) ^ j := by rw [div_pow]; ring
                _ ≤ poissonCoeff m 0 * (1 / 2 : ℝ) ^ j :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                    (by rw [div_le_iff₀ hα_pos]; linarith) j) (poissonCoeff_nonneg m 0)
        _ = poissonCoeff m 0 * ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j := by rw [← Finset.mul_sum]
        _ ≤ (((m + 1 : ℕ) : ℝ) / 2) * 2 := by
              apply mul_le_mul (poissonCoeff_zero_le m) _ (Finset.sum_nonneg (fun _ _ => by positivity))
                (by positivity)
              have hgeom : (∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j) =
                  2 - 2 * (1 / 2 : ℝ) ^ (m + 1) := by
                rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (m + 1)]; ring
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
              linarith
        _ = ((m + 1 : ℕ) : ℝ) := by ring
    -- Helper: pole-vs-`β₁` defect at height `γ`
    have hdef_γ : (poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re -
        (poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - (β₁ : ℂ)))).re ≤ D_def := by
      let z0 : ℂ := (α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1)
      have hz0re : z0.re = -1 := by
        dsimp [z0]
        rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
        change α * (σ - 1) = -1
        dsimp [α, δ]; field_simp [hδ_pos.ne']; ring
      have hshift : (α : ℂ) * ((⟨σ, γ⟩ : ℂ) - (β₁ : ℂ)) = z0 + (((1 - β₁) / δ : ℝ) : ℂ) := by
        have h1 : ((⟨σ, γ⟩ : ℂ) - (β₁ : ℂ)) = ((⟨σ, γ⟩ : ℂ) - 1) + (((1 - β₁ : ℝ) : ℂ)) := by
          apply Complex.ext <;> simp
        rw [h1, mul_add]
        congr 1
        rw [← Complex.ofReal_mul]
        exact_mod_cast (show α * (1 - β₁) = (1 - β₁) / δ by dsimp [α]; ring)
      rw [hshift, ← Complex.sub_re]
      exact poissonTransform_defect_le m hz0re (by positivity)
    have h2AL : (0 : ℝ) ≤ 2 * A_L * L₀ * ((m + 1 : ℕ) : ℝ) := by positivity
    have h2C : (2 * C_pf + 2) * A_L * L₀ * ((m + 1 : ℕ) : ℝ) =
        2 * (C_pf * A_L * L₀ * ((m + 1 : ℕ) : ℝ)) + 2 * A_L * L₀ * ((m + 1 : ℕ) : ℝ) := by ring
    have h2AL1 : (1 : ℝ) ≤ 2 * A_L * L₀ := by nlinarith only [hAL_ge, hL0_ge1]
    have h1AL : ((m + 1 : ℕ) : ℝ) ≤ 2 * A_L * L₀ * ((m + 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2AL1 (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ))
      linarith only [this]
    have hαD : (0 : ℝ) ≤ α * D_def := mul_nonneg hα_pos.le hD_def0
    have hαrun := mul_le_mul_of_nonneg_left hrun_ge hα_pos.le
    have hαdef := mul_le_mul_of_nonneg_left hdef_γ hα_pos.le
    rw [mul_sub] at hαdef
    by_cases hψ1 : ψ₀ = 1
    · -- Case C1: `ψ₀ = 1`, `χ₁ * ψ₀ = χ₁`
      have hprod_eq : χ₁ * ψ₀ = χ₁ := by rw [hψ1, mul_one]
      have hpf2 : (principalFlag ψ₀ * (α : ℂ) *
          poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re =
          α * (poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re := by
        simp [principalFlag, hψ1, Complex.re_ofReal_mul]
      have hpf3 : (principalFlag (χ₁ * ψ₀) * (α : ℂ) *
          poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re = 0 := by
        rw [hprod_eq]; simp [principalFlag, hχ1]
      have hd2 := hdrop ψ₀ hψ0_in γ hγ_le Z2 hZ2 {ρ_k} (Finset.singleton_subset_iff.mpr hρk_Z2)
        (fun _ _ _ h => hχ1 (hψ1 ▸ h.1.symm))
      simp only [Finset.sum_singleton] at hd2
      rw [hpf2] at hB2
      rw [hpf3, zero_add] at hB3
      have hαd2 := mul_le_mul_of_nonneg_left hd2 hα_pos.le
      by_cases hβ1_near : (β₁ : ℂ) ∈ closedBall (⟨2, γ⟩ : ℂ) (33 / 20 : ℝ)
      · have hβ1_Z3 : (β₁ : ℂ) ∈ Z3 := (hZ3 _).mpr ⟨hβ1_near, by rw [hprod_eq]; exact hz1⟩
        have hd3 := hdrop (χ₁ * ψ₀) hchi_in γ hγ_le Z3 hZ3 {(β₁ : ℂ)}
          (Finset.singleton_subset_iff.mpr hβ1_Z3)
          (fun ρ _ hnot h => hnot (Finset.mem_singleton.mpr h.2))
        have hord3 : analyticOrderNatAt (regularizedL (χ₁ * ψ₀)) (β₁ : ℂ) = 1 := by
          rw [hprod_eq, hβ1_simple]
        rw [Finset.sum_singleton, hord3, Nat.cast_one, one_mul] at hd3
        have hαd3 := mul_le_mul_of_nonneg_left hd3 hα_pos.le
        linarith only [hB2, hB3, hL_le, hαd2, hαd3, hαrun, hαdef, h2AL, h2C]
      · have hd3 := hdrop (χ₁ * ψ₀) hchi_in γ hγ_le Z3 hZ3 ∅ (Finset.empty_subset _)
          (fun ρ hρ _ h => hβ1_near (h.2 ▸ ((hZ3 ρ).mp hρ).1))
        simp only [Finset.sum_empty] at hd3
        have hfar := hfar_pole hβ1_near
        have hαd3 := mul_le_mul_of_nonneg_left hd3 hα_pos.le
        linarith only [hB2, hB3, hL_le, hαd2, hαd3, hαrun, hfar, h1AL, hαD, h2C]
    · by_cases hψχ1 : ψ₀ = χ₁
      · -- Case C2: `ψ₀ = χ₁`, `χ₁ * ψ₀ = 1`
        have hprod_eq : χ₁ * ψ₀ = 1 := by rw [hψχ1, ← pow_two, hsq1]
        have hpf2 : (principalFlag ψ₀ * (α : ℂ) *
            poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re = 0 := by
          simp [principalFlag, hψ1]
        have hpf3 : (principalFlag (χ₁ * ψ₀) * (α : ℂ) *
            poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re =
            α * (poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re := by
          rw [hprod_eq]; simp [principalFlag, Complex.re_ofReal_mul]
        have hd3 := hdrop (χ₁ * ψ₀) hchi_in γ hγ_le Z3 hZ3 ∅ (Finset.empty_subset _)
          (fun _ _ _ h => hχ1 (hprod_eq ▸ h.1).symm)
        simp only [Finset.sum_empty] at hd3
        rw [hpf2, zero_add] at hB2
        rw [hpf3] at hB3
        have hαd3 := mul_le_mul_of_nonneg_left hd3 hα_pos.le
        by_cases hβ1_near : (β₁ : ℂ) ∈ closedBall (⟨2, γ⟩ : ℂ) (33 / 20 : ℝ)
        · have hβ1_Z2 : (β₁ : ℂ) ∈ Z2 := (hZ2 _).mpr ⟨hβ1_near, by rw [hψχ1]; exact hz1⟩
          have hne_pair : ρ_k ≠ (β₁ : ℂ) := fun h => hne_ρk ⟨hψχ1, h⟩
          have hsub2 : ({ρ_k, (β₁ : ℂ)} : Finset ℂ) ⊆ Z2 := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hρk_Z2
            · rw [Finset.mem_singleton.mp hz']; exact hβ1_Z2
          have hd2 := hdrop ψ₀ hψ0_in γ hγ_le Z2 hZ2 {ρ_k, (β₁ : ℂ)} hsub2
            (fun ρ _ hnot h => hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.2)))
          rw [Finset.sum_pair hne_pair] at hd2
          have hordβ1 : (analyticOrderNatAt (regularizedL ψ₀) (β₁ : ℂ) : ℝ) = 1 := by
            rw [hψχ1, hβ1_simple, Nat.cast_one]
          rw [hordβ1, one_mul] at hd2
          have hαd2 := mul_le_mul_of_nonneg_left hd2 hα_pos.le
          rw [mul_add] at hαd2
          linarith only [hB2, hB3, hL_le, hαd2, hαd3, hαrun, hαdef, h2AL, h2C]
        · have hd2 := hdrop ψ₀ hψ0_in γ hγ_le Z2 hZ2 {ρ_k}
            (Finset.singleton_subset_iff.mpr hρk_Z2)
            (fun ρ hρ _ h => hβ1_near (h.2 ▸ ((hZ2 ρ).mp hρ).1))
          simp only [Finset.sum_singleton] at hd2
          have hfar := hfar_pole hβ1_near
          have hαd2 := mul_le_mul_of_nonneg_left hd2 hα_pos.le
          linarith only [hB2, hB3, hL_le, hαd2, hαd3, hαrun, hfar, h1AL, hαD, h2C]
      · -- Case C3: `ψ₀ ≠ 1`, `ψ₀ ≠ χ₁`, so `χ₁ * ψ₀ ≠ 1` and `χ₁ * ψ₀ ≠ χ₁`!
        have hprod_ne1 : χ₁ * ψ₀ ≠ 1 := by
          intro h
          apply hψχ1
          calc
            ψ₀ = (χ₁ * χ₁) * ψ₀ := by rw [← pow_two, hsq1, one_mul]
            _ = χ₁ * (χ₁ * ψ₀) := by rw [mul_assoc]
            _ = χ₁ := by rw [h, mul_one]
        have hprod_neχ1 : χ₁ * ψ₀ ≠ χ₁ := by
          intro h
          apply hψ1
          calc
            ψ₀ = (χ₁ * χ₁) * ψ₀ := by rw [← pow_two, hsq1, one_mul]
            _ = χ₁ * (χ₁ * ψ₀) := by rw [mul_assoc]
            _ = 1 := by rw [h, ← pow_two, hsq1]
        have hpf2 : (principalFlag ψ₀ * (α : ℂ) *
            poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re = 0 := by
          simp [principalFlag, hψ1]
        have hpf3 : (principalFlag (χ₁ * ψ₀) * (α : ℂ) *
            poissonTransform m ((α : ℂ) * ((⟨σ, γ⟩ : ℂ) - 1))).re = 0 := by
          simp [principalFlag, hprod_ne1]
        have hd2 := hdrop ψ₀ hψ0_in γ hγ_le Z2 hZ2 {ρ_k} (Finset.singleton_subset_iff.mpr hρk_Z2)
          (fun _ _ _ h => hψχ1 h.1)
        have hd3 := hdrop (χ₁ * ψ₀) hchi_in γ hγ_le Z3 hZ3 ∅ (Finset.empty_subset _)
          (fun _ _ _ h => hprod_neχ1 h.1)
        simp only [Finset.sum_singleton, Finset.sum_empty] at hd2 hd3
        rw [hpf2, zero_add] at hB2
        rw [hpf3, zero_add] at hB3
        have hαd2 := mul_le_mul_of_nonneg_left hd2 hα_pos.le
        have hαd3 := mul_le_mul_of_nonneg_left hd3 hα_pos.le
        linarith only [hB2, hB3, hL_le, hαd2, hαd3, hαrun, h2AL, hαD, h2C]
  -- Step D: Combine `hpos4`, `hpair0`, `hpairγ`, and divide by `α * ((m + 1)^2)`!
  have hcombined : α * ((((m + 1 : ℕ) : ℝ) ^ 2) / 32) ≤
      2 * α * D_def + (4 * C_pf + 2) * A_L * L₀ * ((m + 1 : ℕ) : ℝ) := by
    linarith only [hpos4, hpair0, hpairγ]
  have hrem_small : (4 * C_pf + 2) * A_L * L₀ * ((m + 1 : ℕ) : ℝ) ≤
      α * ((((m + 1 : ℕ) : ℝ) ^ 2) / 64) := by
    have h6 : 4 * C_pf + 2 ≤ 8 * C_pf := by linarith
    have h1 : (4 * C_pf + 2) * A_L * L₀ * δ ≤ ((m + 1 : ℕ) : ℝ) / 64 := by
      have hmul : 64 * ((4 * C_pf + 2) * A_L * L₀ * δ) ≤
          512 * C_pf * A_L * L₀ * (1 - ρ₀.re) := by
        calc
          64 * ((4 * C_pf + 2) * A_L * L₀ * δ)
              ≤ 64 * ((8 * C_pf) * A_L * L₀ * (1 - ρ₀.re)) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 hAL_pos.le) hL0_pos.le)
                  hδ_le_ρ0 hδ_pos.le (by positivity)
          _ = 512 * C_pf * A_L * L₀ * (1 - ρ₀.re) := by ring
      linarith [hm_ge]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ α * ((m + 1 : ℕ) : ℝ) by positivity)
    have hαδ : δ * α = 1 := by dsimp [α]; field_simp [hδ_pos.ne']
    calc
      (4 * C_pf + 2) * A_L * L₀ * ((m + 1 : ℕ) : ℝ)
          = (4 * C_pf + 2) * A_L * L₀ * (δ * α) * ((m + 1 : ℕ) : ℝ) := by rw [hαδ, mul_one]
      _ = ((4 * C_pf + 2) * A_L * L₀ * δ) * (α * ((m + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (((m + 1 : ℕ) : ℝ) / 64) * (α * ((m + 1 : ℕ) : ℝ)) := h2
      _ = α * ((((m + 1 : ℕ) : ℝ) ^ 2) / 64) := by ring
  have hmain_ineq : 1 / 128 ≤ (1 - β₁) / δ * (2 : ℝ) ^ m := by
    have h1 : α * ((((m + 1 : ℕ) : ℝ) ^ 2) / 64) ≤ 2 * α * D_def := by linarith
    have h2 : (((m + 1 : ℕ) : ℝ) ^ 2) / 64 ≤ 2 * D_def := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
      have hαinv : α⁻¹ * α = 1 := inv_mul_cancel₀ hα_pos.ne'
      dsimp [D_def] at this ⊢
      nlinarith
    have hm2_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have h3 : (1 / 128 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 ≤
        ((1 - β₁) / δ * (2 : ℝ) ^ m) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      dsimp [D_def] at h2; linarith
    exact le_of_mul_le_mul_right h3 hm2_pos
  have hlog_ineq : c_P / (128 * A_L) ≤ (1 - β₁) * L₀ * (2 : ℝ) ^ m := by
    have h1 := mul_le_mul_of_nonneg_right hmain_ineq (show 0 ≤ δ * L₀ by positivity)
    have h2 : (1 - β₁) / δ * (2 : ℝ) ^ m * (δ * L₀) = (1 - β₁) * L₀ * (2 : ℝ) ^ m := by
      field_simp [hδ_pos.ne']
    rw [h2] at h1
    have h3 : c_P / A_L ≤ δ * L₀ := by
      have := mul_le_mul_of_nonneg_right hδ_ge_page hL0_pos.le
      have hL0' : L₀ ≠ 0 := hL0_pos.ne'
      have he : c_P / (A_L * L₀) * L₀ = c_P / A_L := by field_simp [hL0']
      linarith
    have h4 : c_P / (128 * A_L) = (1 / 128 : ℝ) * (c_P / A_L) := by ring
    linarith
  have hm_pow_le : (2 : ℝ) ^ m ≤ 4 * Real.exp (512 * C_pf * A_L * L₀ * (1 - ρ₀.re) * Real.log 2) := by
    have hρ0_nn : 0 ≤ 1 - ρ₀.re := by linarith
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 512 * C_pf * A_L * L₀ * (1 - ρ₀.re) by
      positivity)).le
    have hm_r : (m : ℝ) ≤ 512 * C_pf * A_L * L₀ * (1 - ρ₀.re) + 2 := by
      dsimp [m]; push_cast; linarith
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      Real.exp (Real.log 2 * (m : ℝ))
          ≤ Real.exp (Real.log 2 * (512 * C_pf * A_L * L₀ * (1 - ρ₀.re) + 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_r hlog2.le)
      _ = Real.exp (2 * Real.log 2) *
            Real.exp (512 * C_pf * A_L * L₀ * (1 - ρ₀.re) * Real.log 2) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = 4 * Real.exp (512 * C_pf * A_L * L₀ * (1 - ρ₀.re) * Real.log 2) := by
            rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
              Real.exp_log (by norm_num)]
            norm_num
  have hexp_ge : c'_DH / ((1 - β₁) * L₀) ≤
      Real.exp (512 * C_pf * A_L * L₀ * (1 - ρ₀.re) * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : c'_DH ≤ c_P / (512 * A_L) := by
      dsimp [c'_DH]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : c_P / (128 * A_L) ≤
        (1 - β₁) * L₀ * (4 * Real.exp (512 * C_pf * A_L * L₀ * (1 - ρ₀.re) * Real.log 2)) :=
      hlog_ineq.trans (mul_le_mul_of_nonneg_left hm_pow_le (by positivity))
    have h3 : 4 * (c_P / (512 * A_L)) = c_P / (128 * A_L) := by ring
    linarith
  have hlog_ge : Real.log (c'_DH / ((1 - β₁) * L₀)) ≤
      512 * C_pf * A_L * L₀ * (1 - ρ₀.re) * Real.log 2 := by
    have := Real.log_le_log (by positivity) hexp_ge
    rwa [Real.log_exp] at this
  have hfinal : c_DH / L₀ * Real.log (c'_DH / ((1 - β₁) * L₀)) ≤ 1 - ρ₀.re := by
    dsimp [c_DH]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hden : 0 < 512 * C_pf * A_L * Real.log 2 * L₀ := by positivity
    rw [show 1 / (512 * C_pf * A_L * Real.log 2) / L₀ * Real.log (c'_DH / ((1 - β₁) * L₀)) =
        Real.log (c'_DH / ((1 - β₁) * L₀)) / (512 * C_pf * A_L * Real.log 2 * L₀) by ring,
      div_le_iff₀ hden]
    linarith
  exact (min_le_right _ _).trans hfinal

lemma regularizedL_changeLevel_zero {r q : ℕ} [NeZero r] [NeZero q] (hrq : r ∣ q)
    (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : 0 < s.re) (hz : regularizedL χ s = 0) :
    regularizedL (DirichletCharacter.changeLevel hrq χ) s = 0 := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [DirichletCharacter.changeLevel_one]
    have hne1 : s ≠ 1 := fun h => regularizedL_ne_zero_at_one (1 : DirichletCharacter ℂ r) (h ▸ hz)
    simp only [regularizedL, ite_true, LFunctionTrivChar₁, Function.update_of_ne hne1] at hz ⊢
    rw [mul_eq_zero] at hz
    have hL : (1 : DirichletCharacter ℂ r).LFunction s = 0 := hz.resolve_left (sub_ne_zero.mpr hne1)
    change (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s = 0
    rw [← DirichletCharacter.changeLevel_one hrq,
      DirichletCharacter.LFunction_changeLevel hrq 1 (Or.inr hne1), hL, zero_mul, mul_zero]
  · have hχq : DirichletCharacter.changeLevel hrq χ ≠ 1 :=
      fun h => hχ ((DirichletCharacter.changeLevel_eq_one_iff hrq).mp h)
    simp only [regularizedL, hχ, hχq, ite_false] at hz ⊢
    rw [DirichletCharacter.LFunction_changeLevel hrq χ (Or.inl hχ), hz, zero_mul]

/-- Deuring-Heilbronn zero repulsion lifted to arbitrary primitive characters (and `ζ`). -/
theorem deuring_heilbronn_primitive :
    ∃ c_DH c'_DH : ℝ, 0 < c_DH ∧ 0 < c'_DH ∧
      (∀ (r₁ : ℕ) [NeZero r₁] (χ₁ : DirichletCharacter ℂ r₁) (β₁ : ℝ) (ρ₀ : ℂ) (T : ℝ),
        χ₁.IsPrimitive → χ₁ ≠ 1 → χ₁ ^ 2 = 1 →
        β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 →
        0 < ρ₀.re → riemannZeta ρ₀ = 0 →
        0 ≤ T → |ρ₀.im| ≤ T →
          min (1 / 8 : ℝ)
            (c_DH / logHeight r₁ T * Real.log (c'_DH / ((1 - β₁) * logHeight r₁ T))) ≤ 1 - ρ₀.re) ∧
      (∀ (χ₁ χ₂ : OAI.Ostmann.PrimitiveComplexCharacter) (β₁ : ℝ) (ρ₀ : ℂ) (T : ℝ),
        χ₁.character ^ 2 = 1 →
        β₁ < 1 → χ₁.L (β₁ : ℂ) = 0 →
        0 < ρ₀.re → χ₂.L ρ₀ = 0 →
        ¬(χ₂ = χ₁ ∧ ρ₀ = (β₁ : ℂ)) →
        0 ≤ T → |ρ₀.im| ≤ T →
          min (1 / 8 : ℝ)
            (c_DH / logHeight (max χ₁.modulus χ₂.modulus) T *
              Real.log (c'_DH / ((1 - β₁) * logHeight (max χ₁.modulus χ₂.modulus) T))) ≤ 1 - ρ₀.re) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hDH⟩ := deuring_heilbronn
  let c₂' : ℝ := min (1 / 2) (c₂ / 2)
  have hc₂' : 0 < c₂' := lt_min (by norm_num) (by positivity)
  refine ⟨c₁ / 2, c₂', by positivity, hc₂', ?_, ?_⟩
  · intro r₁ _ χ₁ β₁ ρ₀ T _ hχ1 hsq1 hβ1 hz1 hρ0pos hzeta hT0 hγ0
    have hL0 : 0 < logHeight r₁ T := zero_lt_one.trans_le (logHeight_ge_one r₁ T)
    have hρ0le1 : ρ₀.re ≤ 1 := by
      by_contra! hgt; exact riemannZeta_ne_zero_of_one_le_re hgt.le hzeta
    by_cases hpos : c₂' ≤ (1 - β₁) * logHeight r₁ T
    · have hlog : Real.log (c₂' / ((1 - β₁) * logHeight r₁ T)) ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr hpos)
      have hle0 : (c₁ / 2) / logHeight r₁ T * Real.log (c₂' / ((1 - β₁) * logHeight r₁ T)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog
      exact (min_le_right _ _).trans (hle0.trans (by linarith))
    · push Not at hpos
      have hz1' : regularizedL χ₁ (β₁ : ℂ) = 0 := by simpa [regularizedL, hχ1] using hz1
      have hne1 : ρ₀ ≠ 1 := fun h => by
        have hre := congrArg Complex.re h
        exact riemannZeta_ne_zero_of_one_le_re (by simp [hre]) hzeta
      have hz0' : regularizedL (1 : DirichletCharacter ℂ r₁) ρ₀ = 0 := by
        simp only [regularizedL, ite_true, LFunctionTrivChar₁, Function.update_of_ne hne1]
        rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne1, hzeta, mul_zero, mul_zero]
      have hraw := hDH r₁ χ₁ 1 β₁ ρ₀ T hχ1 hsq1 hβ1 hz1' hz0' (fun h => hχ1 h.1.symm) hT0 hγ0
      refine le_trans ?_ hraw
      apply min_le_min le_rfl
      have hlog0 : 0 ≤ Real.log (c₂' / ((1 - β₁) * logHeight r₁ T)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr hpos.le)
      have hc2le : c₂' ≤ c₂ := (min_le_right _ _).trans (by linarith)
      have h1 : Real.log (c₂' / ((1 - β₁) * logHeight r₁ T)) ≤
          Real.log (c₂ / ((1 - β₁) * logHeight r₁ T)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hc2le (by positivity))
      exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hL0.le) h1 hlog0 (by positivity)
  · intro χ₁ χ₂ β₁ ρ₀ T hsq1 hβ1 hz1 hρ0pos hz2 hne hT0 hγ0
    letI : NeZero χ₁.modulus := ⟨χ₁.positive.ne'⟩
    letI : NeZero χ₂.modulus := ⟨χ₂.positive.ne'⟩
    letI : NeZero (max χ₁.modulus χ₂.modulus) := ⟨(χ₁.positive.trans_le (le_max_left _ _)).ne'⟩
    have hLM_ge1 : 1 ≤ logHeight (max χ₁.modulus χ₂.modulus) T := logHeight_ge_one _ T
    have hLM : 0 < logHeight (max χ₁.modulus χ₂.modulus) T := zero_lt_one.trans_le hLM_ge1
    have hρ0le1 : ρ₀.re ≤ 1 := by
      by_contra! hgt
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₂.character
        (Or.inl χ₂.nontrivial) hgt.le hz2
    by_cases hpos : c₂' ≤ (1 - β₁) * logHeight (max χ₁.modulus χ₂.modulus) T
    · have hlog : Real.log (c₂' / ((1 - β₁) * logHeight (max χ₁.modulus χ₂.modulus) T)) ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr hpos)
      have hle0 : (c₁ / 2) / logHeight (max χ₁.modulus χ₂.modulus) T *
          Real.log (c₂' / ((1 - β₁) * logHeight (max χ₁.modulus χ₂.modulus) T)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog
      exact (min_le_right _ _).trans (hle0.trans (by linarith))
    · push Not at hpos
      have hβ1pos : 0 < β₁ := by
        have h1 : 1 - β₁ < c₂' := by nlinarith [hpos, hLM_ge1]
        have h2 : c₂' ≤ 1 / 2 := min_le_left _ _
        linarith
      let q : ℕ := χ₁.modulus * χ₂.modulus
      letI : NeZero q := ⟨mul_ne_zero χ₁.positive.ne' χ₂.positive.ne'⟩
      let ψ₁ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel (dvd_mul_right _ _) χ₁.character
      let ψ₂ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel (dvd_mul_left _ _) χ₂.character
      have hψ1_ne1 : ψ₁ ≠ 1 := fun h =>
        χ₁.nontrivial ((DirichletCharacter.changeLevel_eq_one_iff (dvd_mul_right _ _)).mp h)
      have hψ1_sq : ψ₁ ^ 2 = 1 := by
        dsimp [ψ₁]; rw [← map_pow, hsq1, map_one]
      have hz1' : regularizedL ψ₁ (β₁ : ℂ) = 0 :=
        regularizedL_changeLevel_zero (dvd_mul_right _ _) χ₁.character (by simpa using hβ1pos)
          (by simpa [regularizedL, χ₁.nontrivial, OAI.Ostmann.PrimitiveComplexCharacter.L] using hz1)
      have hz2' : regularizedL ψ₂ ρ₀ = 0 :=
        regularizedL_changeLevel_zero (dvd_mul_left _ _) χ₂.character hρ0pos
          (by simpa [regularizedL, χ₂.nontrivial, OAI.Ostmann.PrimitiveComplexCharacter.L] using hz2)
      have hne' : ¬(ψ₂ = ψ₁ ∧ ρ₀ = (β₁ : ℂ)) := by
        rintro ⟨hψeq, hρeq⟩
        apply hne
        refine ⟨?_, hρeq⟩
        have hcond : χ₂.modulus = χ₁.modulus := by
          have h1 : ψ₁.conductor = χ₁.modulus := by
            dsimp [ψ₁]
            rw [DirichletCharacter.conductor_changeLevel χ₁.character (dvd_mul_right _ _)]
            exact χ₁.primitive
          have h2 : ψ₂.conductor = χ₂.modulus := by
            dsimp [ψ₂]
            rw [DirichletCharacter.conductor_changeLevel χ₂.character (dvd_mul_left _ _)]
            exact χ₂.primitive
          rw [← h1, ← h2, hψeq]
        cases χ₁ with | mk r₁ hr₁ c₁ hp₁ hn₁ =>
        cases χ₂ with | mk r₂ hr₂ c₂ hp₂ hn₂ =>
        dsimp only at hcond hψeq
        subst r₂
        congr 1
        exact (DirichletCharacter.changeLevel_injective (dvd_mul_right r₁ r₁)) hψeq
      have hraw := hDH q ψ₁ ψ₂ β₁ ρ₀ T hψ1_ne1 hψ1_sq hβ1 hz1' hz2' hne' hT0 hγ0
      have hlogq : logHeight q T ≤ 2 * logHeight (max χ₁.modulus χ₂.modulus) T := by
        let M : ℕ := max χ₁.modulus χ₂.modulus
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (χ₁.positive.trans_le (le_max_left _ _))
        have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
        have hqM : (q : ℝ) ≤ (M : ℝ) ^ 2 := by
          have : q ≤ M * M := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
          simpa [pow_two] using (show (q : ℝ) ≤ (M * M : ℕ) by exact_mod_cast this)
        have harg : 2 * (q : ℝ) * (2 + |T|) ≤ (2 * (M : ℝ) * (2 + |T|)) ^ 2 := by
          have hT2 : 2 ≤ 2 + |T| := le_add_of_nonneg_right (abs_nonneg T)
          nlinarith [mul_nonneg (show 0 ≤ (M : ℝ) ^ 2 by positivity) (show 0 ≤ 2 + |T| by positivity)]
        unfold logHeight
        simpa [Real.log_pow, M, Nat.cast_max] using Real.log_le_log (by positivity) harg
      have hLq : 0 < logHeight q T := zero_lt_one.trans_le (logHeight_ge_one q T)
      refine le_trans ?_ hraw
      apply min_le_min le_rfl
      have hlog0 : 0 ≤ Real.log (c₂' / ((1 - β₁) * logHeight (max χ₁.modulus χ₂.modulus) T)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr hpos.le)
      have hc2le : c₂' ≤ c₂ / 2 := min_le_right _ _
      have hrat : c₂' / ((1 - β₁) * logHeight (max χ₁.modulus χ₂.modulus) T) ≤
          c₂ / ((1 - β₁) * logHeight q T) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : c₂' * ((1 - β₁) * logHeight q T) ≤
            (c₂ / 2) * ((1 - β₁) * (2 * logHeight (max χ₁.modulus χ₂.modulus) T)) :=
          mul_le_mul hc2le (mul_le_mul_of_nonneg_left hlogq (by linarith)) (by positivity) (by positivity)
        linarith
      have hlogle := Real.log_le_log (by positivity) hrat
      have hcoef : (c₁ / 2) / logHeight (max χ₁.modulus χ₂.modulus) T ≤ c₁ / logHeight q T := by
        rw [div_le_div_iff₀ hLM hLq]; nlinarith
      exact mul_le_mul hcoef hlogle hlog0 (by positivity)

end ZeroRepulsion

/-!
## Section 3: Major Arcs Decomposition, Gallagher Bounds, and Dichotomy
-/
section MajorArcs

open Finset Real Complex MeasureTheory Set DirichletCharacter OAI.Ostmann
open u9 u9.BombieriVinogradov.qA aY.jZ aY.zW aY.jR aY.d5 aY.iw
open scoped BigOperators Classical Interval Topology

noncomputable def wPrime (p : ℕ) : ℂ := ((Real.log (p : ℝ) : ℝ) : ℂ)

noncomputable def S_w (F : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ F, wPrime p * dS ((p : ℝ) * t)

noncomputable def S_w_char {q : ℕ} (F : Finset ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  aY.jR.s7 F (fun p => wPrime p * dS ((p : ℝ) * t)) χ

noncomputable def o8_w {r s : ℕ} (F : Finset ℕ)
    (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s) (m : ℕ) (h : ℝ) : ℂ :=
  ∫ t in Set.Icc (-h) h, S_w_char F α t * S_w_char F β t * dS (-(m : ℝ) * t)

noncomputable def gT_w {r s : ℕ} (F : Finset ℕ) (N P m : ℕ)
    (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s) : ℂ :=
  ∑ q ∈ Finset.Icc 1 P,
    aY.jZ.coefficient α β m q * o8_w F α β m ((P : ℝ) / ((q : ℝ) * N))

noncomputable def tB_w (F : Finset ℕ) (N P m : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    (Binary13.q5.arcs N P).indicator (fun t => S_w F t ^ 2 * dS (-(m : ℝ) * t)) t

lemma continuous_S_w (F : Finset ℕ) : Continuous (S_w F) := by
  unfold S_w dS
  fun_prop

lemma continuous_S_w_char {q : ℕ} (F : Finset ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous (S_w_char F χ) := by
  unfold S_w_char aY.jR.s7 dS
  fun_prop

lemma periodic_S_w (F : Finset ℕ) : Function.Periodic (S_w F) 1 := by
  intro t
  unfold S_w
  apply Finset.sum_congr rfl
  intro p _
  have hp : dS (p : ℝ) = 1 := by
    simpa only [Int.cast_natCast] using aY.jR.als (p : ℤ)
  rw [mul_add, mul_one, Gd, hp, mul_one]

lemma periodic_S_w_sq_mode (F : Finset ℕ) (m : ℕ) :
    Function.Periodic (fun t => S_w F t ^ 2 * dS (-(m : ℝ) * t)) 1 := by
  intro t
  dsimp only
  have hm : dS (-(m : ℝ)) = 1 := by
    simpa only [Int.cast_neg, Int.cast_natCast] using aY.jR.als (-(m : ℤ))
  rw [periodic_S_w F t, mul_add, mul_one, Gd, hm, mul_one]

lemma S_w_char_one {q : ℕ} (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Coprime q) (t : ℝ) :
    S_w_char F (1 : DirichletCharacter ℂ q) t = S_w F t := by
  unfold S_w_char aY.jR.s7 S_w
  apply Finset.sum_congr rfl
  intro p hp
  rw [inv_one, MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr (hF p hp)), mul_one]

lemma S_w_eq_K3 {Q q : ℕ} [NeZero Q] [NeZero q] (hq : q ∣ Q)
    (F : Finset ℕ) (a : ℕ) (t : ℝ) :
    S_w F ((a : ℝ) / q + t) =
      aY.jR.K3 (Q := Q) F (fun p => wPrime p * dS ((p : ℝ) * t)) (Q / q * a) := by
  unfold S_w aY.jR.K3
  apply Finset.sum_congr rfl
  intro p _
  rw [vI.Tz]
  have hmul : ((Q / q : ℕ) : ℝ) * (q : ℝ) = Q := by exact_mod_cast Nat.div_mul_cancel hq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have ha : (p : ℝ) * ((a : ℝ) / q + t) = (p : ℝ) * t + ((Q / q * a : ℕ) : ℝ) * p / Q := by
    push_cast
    field_simp [hq0, hQ0]
    nlinarith [congrArg (fun x : ℝ => x * (a : ℝ) * (p : ℝ)) hmul]
  rw [ha, Gd]
  ring

lemma S_w_char_primitive {Q : ℕ} [NeZero Q] (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Coprime Q) (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    S_w_char F χ t = S_w_char F χ.primitiveCharacter t := by
  unfold S_w_char aY.jR.s7
  apply Finset.sum_congr rfl
  intro p hp
  have he := χ.primitiveCharacter_apply_of_isCoprime
    (Nat.isCoprime_iff_coprime.mpr (hF p hp))
  simp only [Int.cast_natCast] at he
  rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', he]

lemma o8_w_primitive {Q : ℕ} [NeZero Q] (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Coprime Q) (χ ψ : DirichletCharacter ℂ Q) (m : ℕ) (h : ℝ) :
    o8_w F χ ψ m h = o8_w F χ.primitiveCharacter ψ.primitiveCharacter m h := by
  unfold o8_w
  simp_rw [S_w_char_primitive F hF]

lemma integral_S_w_shift_eq {Q q : ℕ} [NeZero Q] [NeZero q] (hq : q ∣ Q)
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Coprime Q) (m : ℕ) (h : ℝ) :
    (∫ t in Set.Icc (-h) h,
      (∑ a ∈ (Finset.range q).filter (fun a => q.Coprime a),
        ZMod.stdAddChar ((a : ZMod q) * (-(m : ZMod q))) *
          S_w F ((a : ℝ) / q + t) ^ 2) * dS (-(m : ℝ) * t)) =
      ∑ χ : DirichletCharacter ℂ Q, ∑ ψ : DirichletCharacter ℂ Q,
        aY.jZ.qU χ ψ m q * o8_w F χ ψ m h := by
  have hphase : Continuous (fun t : ℝ => dS (-(m : ℝ) * t)) := by
    unfold dS
    fun_prop
  have hint (χ ψ : DirichletCharacter ℂ Q) :
      IntegrableOn (fun t : ℝ =>
        aY.jZ.qU χ ψ m q *
          (S_w_char F χ t * (S_w_char F ψ t * dS (-(m : ℝ) * t)))) (Set.Icc (-h) h) :=
    (continuous_const.mul ((continuous_S_w_char F χ).mul
      ((continuous_S_w_char F ψ).mul hphase))).continuousOn.integrableOn_Icc
  have point (t : ℝ) := aY.jR.aJE hq F (fun p => wPrime p * dS ((p : ℝ) * t)) hF m
  simp only [← S_w_eq_K3 hq] at point
  simp_rw [point, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro χ _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro ψ _
      rw [integral_const_mul]
      congr 1
      unfold o8_w S_w_char
      simp only [mul_assoc]
    · intro ψ _
      exact hint χ ψ
  · intro χ _
    exact integrable_finsetSum _ (fun ψ _ => hint χ ψ)

set_option maxHeartbeats 4000000 in
lemma tB_w_eq_decomp (F : Finset ℕ) (N P m : ℕ)
    (hPN : P ≤ N) (hbudget : 2 * P * P < N) (hF : ∀ p ∈ F, p.Prime ∧ P < p) :
    tB_w F N P m =
      gT_w F N P m (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) +
      (∑ ψ ∈ aY.jR.sK P, gT_w F N P m (1 : DirichletCharacter ℂ 1) ψ.character) +
      (∑ χ ∈ aY.jR.sK P, gT_w F N P m χ.character (1 : DirichletCharacter ℂ 1)) +
      ∑ χ ∈ aY.jR.sK P, ∑ ψ ∈ aY.jR.sK P, gT_w F N P m χ.character ψ.character := by
  have hc : Continuous (fun t => S_w F t ^ 2 * dS (-(m : ℝ) * t)) :=
    ((continuous_S_w F).pow 2).mul (by unfold dS; fun_prop)
  have h1 : tB_w F N P m =
      ∑ q ∈ Finset.Icc 1 P,
        if hq : q ≠ 0 then
          letI : NeZero q := ⟨hq⟩
          ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
            (∑ a ∈ (Finset.range q).filter (fun a => q.Coprime a),
              ZMod.stdAddChar ((a : ZMod q) * (-(m : ZMod q))) *
                S_w F ((a : ℝ) / q + t) ^ 2) * dS (-(m : ℝ) * t)
        else 0 := by
    unfold tB_w
    rw [aY.DM.aYj, aY.jR.ato hPN hbudget _ hc (periodic_S_w_sq_mode F m)]
    apply Finset.sum_congr rfl
    intro q hq
    have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    letI : NeZero q := ⟨hq0⟩
    rw [dite_eq_left hq0]
    have hcop : (Finset.range q).filter (fun a => a.Coprime q) =
        (Finset.range q).filter (fun a => q.Coprime a) := by
      ext a
      simp only [Finset.mem_filter, Nat.coprime_comm]
    rw [hcop, ← integral_finsetSum]
    · apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      dsimp only
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_add, Gd, aY.jR.aDW]
      ring
    · intro a _
      exact (hc.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc
  letI : NeZero P.factorial := ⟨P.factorial_ne_zero⟩
  have hu : ∀ p ∈ F, p.Coprime P.factorial := fun p hp =>
    aY.jR.aD8 (hF p hp).1 (hF p hp).2
  have h2 : tB_w F N P m =
      ∑ χ : DirichletCharacter ℂ P.factorial, ∑ ψ : DirichletCharacter ℂ P.factorial,
        gT_w F N P m χ.primitiveCharacter ψ.primitiveCharacter := by
    rw [h1]
    have each (q : ℕ) (hq : q ∈ Finset.Icc 1 P) :
        (if hq0 : q ≠ 0 then
          letI : NeZero q := ⟨hq0⟩
          ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
            (∑ a ∈ (Finset.range q).filter (fun a => q.Coprime a),
              ZMod.stdAddChar ((a : ZMod q) * (-(m : ZMod q))) *
                S_w F ((a : ℝ) / q + t) ^ 2) * dS (-(m : ℝ) * t)
        else 0) =
          ∑ χ : DirichletCharacter ℂ P.factorial, ∑ ψ : DirichletCharacter ℂ P.factorial,
            aY.jZ.coefficient χ.primitiveCharacter ψ.primitiveCharacter m q *
              o8_w F χ.primitiveCharacter ψ.primitiveCharacter m ((P : ℝ) / ((q : ℝ) * N)) := by
      have hqp := (Finset.mem_Icc.mp hq).1
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      have hd : q ∣ P.factorial := Nat.dvd_factorial hqp (Finset.mem_Icc.mp hq).2
      rw [dite_eq_left hq0, integral_S_w_shift_eq hd F hu m]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro ψ _
      rw [aY.jR.aJu _ _ _ _ hd, o8_w_primitive F hu]
    unfold gT_w
    rw [Finset.sum_congr rfl each, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.sum_comm]
  have hzero : ∀ r s (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s),
      P < r ∨ P < s → gT_w F N P m α β = 0 := by
    intro r s α β h
    apply Finset.sum_eq_zero
    intro q hq
    have hn : ¬ Nat.lcm r s ∣ q := by
      intro hd
      have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
      have hqP : q ≤ P := (Finset.mem_Icc.mp hq).2
      have hr := Nat.le_of_dvd hq0 ((Nat.dvd_lcm_left r s).trans hd)
      have hs := Nat.le_of_dvd hq0 ((Nat.dvd_lcm_right r s).trans hd)
      rcases h with h | h <;> omega
    rw [aY.zW.D9 α β m q hn, zero_mul]
  have hright {r : ℕ} (α : DirichletCharacter ℂ r) :
      (∑ ψ : DirichletCharacter ℂ P.factorial, gT_w F N P m α ψ.primitiveCharacter) =
        gT_w F N P m α (1 : DirichletCharacter ℂ 1) +
          ∑ ψ ∈ aY.jR.sK P, gT_w F N P m α ψ.character :=
    aY.jR.akq P (fun _ ψ => gT_w F N P m α ψ) (fun s ψ hs => hzero _ s α ψ (Or.inr hs))
  rw [h2]
  have hstep1 :
      (∑ χ : DirichletCharacter ℂ P.factorial, ∑ ψ : DirichletCharacter ℂ P.factorial,
        gT_w F N P m χ.primitiveCharacter ψ.primitiveCharacter) =
        ∑ χ : DirichletCharacter ℂ P.factorial,
          (gT_w F N P m χ.primitiveCharacter (1 : DirichletCharacter ℂ 1) +
            ∑ ψ ∈ aY.jR.sK P, gT_w F N P m χ.primitiveCharacter ψ.character) := by
    apply Finset.sum_congr rfl
    intro χ _
    exact hright χ.primitiveCharacter
  rw [hstep1, Finset.sum_add_distrib]
  have hleft1 :
      (∑ χ : DirichletCharacter ℂ P.factorial,
        gT_w F N P m χ.primitiveCharacter (1 : DirichletCharacter ℂ 1)) =
        gT_w F N P m (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) +
          ∑ χ ∈ aY.jR.sK P, gT_w F N P m χ.character (1 : DirichletCharacter ℂ 1) :=
    aY.jR.akq P (fun _ χ => gT_w F N P m χ (1 : DirichletCharacter ℂ 1))
      (fun r χ hr => hzero r _ χ _ (Or.inl hr))
  have hleft2 :
      (∑ χ : DirichletCharacter ℂ P.factorial,
        ∑ ψ ∈ aY.jR.sK P, gT_w F N P m χ.primitiveCharacter ψ.character) =
        (∑ ψ ∈ aY.jR.sK P, gT_w F N P m (1 : DirichletCharacter ℂ 1) ψ.character) +
          ∑ χ ∈ aY.jR.sK P, ∑ ψ ∈ aY.jR.sK P, gT_w F N P m χ.character ψ.character := by
    rw [Finset.sum_comm]
    calc
      (∑ ψ ∈ aY.jR.sK P, ∑ χ : DirichletCharacter ℂ P.factorial,
          gT_w F N P m χ.primitiveCharacter ψ.character) =
          ∑ ψ ∈ aY.jR.sK P,
            (gT_w F N P m (1 : DirichletCharacter ℂ 1) ψ.character +
              ∑ χ ∈ aY.jR.sK P, gT_w F N P m χ.character ψ.character) := by
            apply Finset.sum_congr rfl
            intro ψ _
            exact aY.jR.akq P (fun _ χ => gT_w F N P m χ ψ.character)
              (fun r χ hr => hzero r _ χ ψ.character (Or.inl hr))
      _ = (∑ ψ ∈ aY.jR.sK P, gT_w F N P m (1 : DirichletCharacter ℂ 1) ψ.character) +
            ∑ ψ ∈ aY.jR.sK P, ∑ χ ∈ aY.jR.sK P, gT_w F N P m χ.character ψ.character :=
          Finset.sum_add_distrib
      _ = (∑ ψ ∈ aY.jR.sK P, gT_w F N P m (1 : DirichletCharacter ℂ 1) ψ.character) +
            ∑ χ ∈ aY.jR.sK P, ∑ ψ ∈ aY.jR.sK P, gT_w F N P m χ.character ψ.character :=
          congrArg ((∑ ψ ∈ aY.jR.sK P, gT_w F N P m (1 : DirichletCharacter ℂ 1) ψ.character) + ·)
            Finset.sum_comm
  rw [hleft1, hleft2]
  abel

lemma gT_w_symm {r s : ℕ} (F : Finset ℕ) (N P m : ℕ)
    (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s) :
    gT_w F N P m α β = gT_w F N P m β α := by
  unfold gT_w
  apply Finset.sum_congr rfl
  intro q _
  rw [aY.jR.aPs]
  congr 1
  unfold o8_w
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro t _
  ring

lemma norm_o8_w_le {r s : ℕ} (F : Finset ℕ)
    (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s) (m : ℕ) {h H : ℝ} (hh : h ≤ H) :
    ‖o8_w F α β m h‖ ≤ aY.jR.g5 (S_w_char F α) H * aY.jR.g5 (S_w_char F β) H := by
  have hphase : Continuous (fun t : ℝ => dS (-(m : ℝ) * t)) := by
    unfold dS
    fun_prop
  have hb := aY.jR.ajq (S_w_char F α) (S_w_char F β)
    (fun t => dS (-(m : ℝ) * t))
    (continuous_S_w_char F α) (continuous_S_w_char F β) hphase
    (fun t => (aOg _).le) h
  exact hb.trans (mul_le_mul (aY.jR.DB (continuous_S_w_char F α) hh)
    (aY.jR.DB (continuous_S_w_char F β) hh) (aY.jR.oX _ _) (aY.jR.oX _ _))

lemma norm_gT_w_le {r s : ℕ} [NeZero r] [NeZero s] (F : Finset ℕ) (N P m : ℕ)
    (hN : 0 < N) (hm : 0 < m) (he : Even m)
    (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s)
    (hα : α.IsPrimitive) (hβ : β.IsPrimitive) :
    ‖gT_w F N P m α β‖ ≤
      aY.jR.rJ * aY.d5.c8 m * aY.iw.oF m r s *
        (aY.jR.g5 (S_w_char F α) ((P : ℝ) / ((Nat.lcm r s : ℝ) * N)) *
          aY.jR.g5 (S_w_char F β) ((P : ℝ) / ((Nat.lcm r s : ℝ) * N))) := by
  let L := Nat.lcm r s
  let Q := (Finset.Icc 1 P).filter (fun q => L ∣ q)
  have hL : 0 < L := Nat.lcm_pos (NeZero.pos r) (NeZero.pos s)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have heq : gT_w F N P m α β =
      ∑ q ∈ Q, aY.jZ.coefficient α β m q * o8_w F α β m ((P : ℝ) / ((q : ℝ) * N)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hn : ¬ L ∣ q := fun hd => hnot (Finset.mem_filter.mpr ⟨hq, hd⟩)
    rw [aY.zW.D9 α β m q hn, zero_mul]
  rw [heq]
  have hraw := aY.d5.aPd (by norm_num : (0 : ℝ) < 1 / 1000000)
    (by norm_num : (1 / 1000000 : ℝ) ≤ 1 / 6) hα hβ m hm he Q
    (fun q => o8_w F α β m ((P : ℝ) / ((q : ℝ) * N)))
    (aY.jR.g5 (S_w_char F α) ((P : ℝ) / ((L : ℝ) * N)))
    (aY.jR.g5 (S_w_char F β) ((P : ℝ) / ((L : ℝ) * N)))
    (aY.jR.oX _ _) (aY.jR.oX _ _) (by
      intro q hq
      apply norm_o8_w_le
      have hqp : 0 < q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hLq : L ≤ q := Nat.le_of_dvd hqp (Finset.mem_filter.mp hq).2
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg P) (mul_pos hLr hNr)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hLq) hNr.le))
  rw [aY.iw.axa r s (NeZero.pos r) (NeZero.pos s)] at hraw
  have hcast : (((Nat.lcm r s / Nat.gcd m (Nat.lcm r s) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) =
      aY.iw.DJ m r s := by
    unfold aY.iw.DJ
    rw [Nat.gcd_comm]
  change ‖∑ q ∈ Q, aY.jZ.coefficient α β m q * o8_w F α β m ((P : ℝ) / ((q : ℝ) * N))‖ ≤
      aY.jR.rJ * aY.d5.c8 m *
        min (aY.iw.bY r s) (((Nat.lcm r s / Nat.gcd m (Nat.lcm r s) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) *
        _ at hraw
  rw [hcast] at hraw
  exact hraw

lemma c8_le_two_singular {m : ℕ} (hm : 0 < m) (he : Even m) :
    aY.d5.c8 m ≤ 2 * kG.singular m := by
  rw [aY.d5.adU m hm]
  unfold kG.singular
  have h2mem : 2 ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hm.ne'⟩
  have hsplit : (∏ p ∈ m.primeFactors, aY.d5.n5 p) =
      aY.d5.n5 2 * ∏ p ∈ m.primeFactors.erase 2, aY.d5.n5 p := by
    rw [Finset.mul_prod_erase _ _ h2mem]
  have hn5_2 : aY.d5.n5 2 = 2 := by
    unfold aY.d5.n5
    norm_num
  have hfilter : m.primeFactors.filter (fun p => 2 < p) = m.primeFactors.erase 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hmem, hp2⟩
      exact ⟨by omega, hmem⟩
    · rintro ⟨hne, hmem⟩
      have hp2 : 2 ≤ p := hmem.1.two_le
      exact ⟨hmem, by omega⟩
  rw [hsplit, hn5_2, hfilter]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.prod_le_prod₀
  · intro p hp
    have hmem := (Finset.mem_erase.mp hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hmem).one_lt
    unfold aY.d5.n5
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · intro p hp
    have hne := (Finset.mem_erase.mp hp).1
    have hmem := (Finset.mem_erase.mp hp).2
    have hp_prime := Nat.prime_of_mem_primeFactors hmem
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp_prime.two_le; omega)
    unfold aY.d5.n5
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

noncomputable def E1_w (N Y : ℕ) (t : ℝ) : ℂ :=
  S_w ((Finset.Ioc Y N).filter Nat.Prime) t - CX.jW N Y t

lemma continuous_E1_w (N Y : ℕ) : Continuous (E1_w N Y) :=
  (continuous_S_w _).sub (CX.NV N Y)

lemma E1_w_eq_sum (N Y : ℕ) (t : ℝ) :
    E1_w N Y t = ∑ n ∈ Finset.Ioc Y N, (jP.primeLog n - 1) * dS ((n : ℝ) * t) := by
  unfold E1_w S_w CX.jW
  rw [Finset.sum_filter]
  simp_rw [← aY.jR.OH]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Prime
  · simp only [hn, ite_true, wPrime, jP.primeLog]
    ring
  · simp only [hn, ite_false, zero_sub, wPrime, jP.primeLog]
    ring

lemma norm_E1_w_eq (N Y : ℕ) (t : ℝ) :
    ‖E1_w N Y t‖ =
      ‖∑ n : Finset.Ioc Y N, (jP.primeLog n.val - 1) * OAI.Ostmann.Vv (-((n.val : ℝ) * t))‖ := by
  have hc (n : ℕ) : star (jP.primeLog n - 1) = jP.primeLog n - 1 := by
    unfold jP.primeLog
    split_ifs
    · simp only [star_sub, star_one, Complex.star_def, Complex.conj_ofReal]
    · simp
  have he : E1_w N Y t =
      star (∑ n ∈ Finset.Ioc Y N, (jP.primeLog n - 1) * OAI.Ostmann.Vv (-((n : ℝ) * t))) := by
    rw [E1_w_eq_sum, star_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [star_mul, hc]
    change _ = (starRingEnd ℂ) (OAI.Ostmann.Vv (-((n : ℝ) * t))) * (jP.primeLog n - 1)
    rw [OAI.Ostmann.V21x, neg_neg, aY.jR.OH]
    ring
  rw [he, norm_star, Finset.sum_coe_sort (Finset.Ioc Y N)
    (fun n : ℕ => (jP.primeLog n - 1) * OAI.Ostmann.Vv (-((n : ℝ) * t)))]

lemma g5_E1_w_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Y : ℕ) (P : ℝ),
      2 ≤ N → 1 ≤ Real.log (N : ℝ) → 4 ≤ Y → Y ≤ N → N ≤ 11 * Y →
      1 ≤ P → P ≤ (N : ℝ) →
      aY.jR.g5 (E1_w N Y) (P / (N : ℝ)) ≤
        C * Real.sqrt (N : ℝ) *
          (oc.ko (1 / 10000) ((N : ℝ) ^ 6) N ((N : ℝ) / P) +
            P * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
  obtain ⟨A, hA, hwin⟩ := oc.ayF (1 / 10000) (by norm_num) (by norm_num)
  obtain ⟨B, hB, hg⟩ := aY.Gallagher.alf
  let K0 : ℝ := (34 : ℝ) * (50000 * A + 360 * 11 + 2)
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  refine ⟨Real.sqrt B * K0, mul_pos (Real.sqrt_pos.mpr hB) hK0, ?_⟩
  intro N Y P hN hlog hY hYN hKY hP hPN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  let H : ℝ := (N : ℝ) / P
  have hH : 1 ≤ H := (le_div_iff₀ hP0).mpr (by simpa using hPN)
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hHN : H ≤ (N : ℝ) := (div_le_iff₀ hP0).mpr (by nlinarith)
  have hrad : 1 / H = P / (N : ℝ) := by dsimp [H]; field_simp
  let Z : ℝ := oc.ko (1 / 10000) ((N : ℝ) ^ 6) N H
  let M : ℝ := K0 * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 / H + Z)
  have hZ : 0 ≤ Z := oc.Qc (1 / 10000) ((N : ℝ) ^ 6) N H hN0.le hH0.le
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hshort : ∀ u v : ℝ, u ≤ v → v - u ≤ 2 * H →
      ‖∑ i ∈ (univ : Finset (Finset.Ioc Y N)).filter (fun i => u ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ v),
        (jP.primeLog i.val - 1)‖ ≤ M * H := by
    intro u v _ hwidth
    have hsub : ((Finset.Ioc Y N).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v)) =
        Finset.Ioc (oc.wP Y u) (oc.zG N v) := oc.aOI N Y u v
    have hw :
        ‖∑ n ∈ (Finset.Ioc Y N).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v),
          (jP.primeLog n - 1)‖ ≤ M * H := by
      rw [hsub]
      let a := oc.wP Y u
      let b := oc.zG N v
      have haY : Y ≤ a := le_max_left _ _
      have hbN : b ≤ N := min_le_left _ _
      have hlen : (b : ℝ) - a ≤ 3 * H := oc.aIO N Y u v H hH hwidth
      have hB2 : (2 : ℝ) ≤ (N : ℝ) ^ 6 := by
        have hp6 := pow_le_pow_right₀ hN1 (show 1 ≤ 6 by omega)
        simp only [pow_one] at hp6
        exact (show (2 : ℝ) ≤ N by exact_mod_cast hN).trans hp6
      have hM6 : (N : ℝ) ^ 6 + 1 ≤ ((N ^ 6 + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hmodel := hwin ((N : ℝ) ^ 6) (N ^ 6 + 1) N Y 11 a b H hB2 hM6 hY hYN hKY haY hbN hH0 hlen
      have herr := oc.aL0 1 (by norm_num) N hN (by omega) hlog
      have hpr := lP.akG N hN hlog
      have hcoef : A * oc.modelError 1 (1 / 10000) ((N : ℝ) ^ 6) (N ^ 6 + 1) N +
          360 * (11 : ℝ) * H * Z + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
          (50000 * A + 360 * 11 + 2) *
            ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 + H * Z) := by
        have h1 : A * oc.modelError 1 (1 / 10000) ((N : ℝ) ^ 6) (N ^ 6 + 1) N ≤
            (50000 * A) * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
          (mul_le_mul_of_nonneg_left herr hA.le).trans_eq (by ring)
        have hp1 : 0 ≤ (50000 * A + 2) * (H * Z) := by positivity
        have hp2 : 0 ≤ (360 * (11 : ℝ)) * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
          positivity
        nlinarith only [h1, hpr, hp1, hp2]
      have htot := mul_le_mul_of_nonneg_left hcoef (by norm_num : (0 : ℝ) ≤ ((3 * 11 + 1 : ℕ) : ℝ))
      refine hmodel.trans (htot.trans ?_)
      apply le_of_eq
      dsimp [K0, M, Z]
      field_simp [hH0.ne']
    simp only [Finset.sum_filter] at hw ⊢
    rw [Finset.sum_coe_sort (Finset.Ioc Y N)
      (fun n : ℕ => if u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v then jP.primeLog n - 1 else 0)]
    exact hw
  have hh := hg (ι := Finset.Ioc Y N) (fun n => jP.primeLog n.val - 1) (fun n => (n.val : ℝ))
    N H M hN0 hH0 hHN hM
    (fun n => ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.mem_Ioc.mp n.property).2⟩) hshort
  have hg5_le : aY.jR.g5 (E1_w N Y) (1 / H) ≤ Real.sqrt B * Real.sqrt (N : ℝ) * M := by
    unfold aY.jR.g5
    simp_rw [norm_E1_w_eq]
    calc
      Real.sqrt (∫ t in Set.Icc (-(1 / H)) (1 / H),
          ‖∑ n : Finset.Ioc Y N,
            (jP.primeLog n.val - 1) * OAI.Ostmann.Vv (-((n.val : ℝ) * t))‖ ^ 2)
          ≤ Real.sqrt (B * (N : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hh
      _ = Real.sqrt B * Real.sqrt (N : ℝ) * M := by
          rw [Real.sqrt_mul (mul_nonneg hB.le hN0.le), Real.sqrt_mul hB.le,
            Real.sqrt_sq_eq_abs, abs_of_nonneg hM]
  rw [← hrad]
  have hpow : (N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 / H =
      P * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have he : (N : ℝ) ^ (2501 / 5000 : ℝ) = (N : ℝ) ^ (-2499 / 5000 : ℝ) * (N : ℝ) := by
      calc
        (N : ℝ) ^ (2501 / 5000 : ℝ) = (N : ℝ) ^ ((-2499 / 5000 : ℝ) + 1) := by congr 1; norm_num
        _ = (N : ℝ) ^ (-2499 / 5000 : ℝ) * (N : ℝ) := by rw [Real.rpow_add hN0, Real.rpow_one]
    rw [he]
    dsimp [H]
    field_simp [hN0.ne', hP0.ne']
  calc
    aY.jR.g5 (E1_w N Y) (1 / H) ≤ Real.sqrt B * Real.sqrt (N : ℝ) * M := hg5_le
    _ = (Real.sqrt B * K0) * Real.sqrt (N : ℝ) *
          (Z + P * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
        dsimp [M]
        rw [hpow]
        ring

lemma g5_jW_le (N Y : ℕ) {h : ℝ} (hh : h ≤ 1 / 2) :
    aY.jR.g5 (CX.jW N Y) h ≤ Real.sqrt (N : ℝ) := by
  have hfull : aY.jR.g5 (CX.jW N Y) (1 / 2) ≤ Real.sqrt (N : ℝ) := by
    unfold aY.jR.g5
    apply Real.sqrt_le_sqrt
    simpa only [intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      integral_Icc_eq_integral_Ioc] using CX.aXy N Y
  exact (aY.jR.DB (CX.NV N Y) hh).trans hfull

lemma norm_S_w_char_eq (χ : OAI.Ostmann.PrimitiveComplexCharacter) (N Y : ℕ) (t : ℝ) :
    ‖S_w_char ((Finset.Ioc Y N).filter Nat.Prime) χ.character t‖ =
      ‖∑ n : Finset.Ioc Y N,
        (jP.primeLog n.val * χ.character (n.val : ZMod χ.modulus)) *
          OAI.Ostmann.Vv (-((n.val : ℝ) * t))‖ := by
  have hsum :
      (∑ p ∈ (Finset.Ioc Y N).filter Nat.Prime,
        (wPrime p * dS ((p : ℝ) * t)) * χ.character⁻¹ (p : ZMod χ.modulus)) =
        ∑ n ∈ Finset.Ioc Y N,
          (jP.primeLog n * χ.character⁻¹ (n : ZMod χ.modulus)) * dS ((n : ℝ) * t) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n.Prime
    · simp only [hn, ite_true, wPrime, jP.primeLog]
      ring
    · simp only [hn, ite_false, jP.primeLog, zero_mul]
  have hstar_log (n : ℕ) : star (jP.primeLog n) = jP.primeLog n := by
    unfold jP.primeLog
    split_ifs
    · simp only [Complex.star_def, Complex.conj_ofReal]
    · simp
  have he : S_w_char ((Finset.Ioc Y N).filter Nat.Prime) χ.character t =
      star (∑ n ∈ Finset.Ioc Y N,
        (jP.primeLog n * χ.character (n : ZMod χ.modulus)) * OAI.Ostmann.Vv (-((n : ℝ) * t))) := by
    unfold S_w_char aY.jR.s7
    rw [hsum, star_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [star_mul, star_mul, hstar_log, MulChar.star_apply']
    have hv : star (OAI.Ostmann.Vv (-((n : ℝ) * t))) = dS ((n : ℝ) * t) := by
      change (starRingEnd ℂ) (OAI.Ostmann.Vv (-((n : ℝ) * t))) = dS ((n : ℝ) * t)
      rw [OAI.Ostmann.V21x, neg_neg, aY.jR.OH]
    rw [hv]
    ring
  rw [he, norm_star, Finset.sum_coe_sort (Finset.Ioc Y N)
    (fun n : ℕ => (jP.primeLog n * χ.character (n : ZMod χ.modulus)) *
      OAI.Ostmann.Vv (-((n : ℝ) * t)))]

lemma g5_S_w_char_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : OAI.Ostmann.PrimitiveComplexCharacter) (N Y : ℕ) (P : ℝ),
      2 ≤ N → 1 ≤ Real.log (N : ℝ) → 4 ≤ Y → Y ≤ N → N ≤ 11 * Y →
      1 ≤ P → (χ.modulus : ℝ) ≤ P → P ≤ (N : ℝ) →
      aY.jR.g5 (S_w_char ((Finset.Ioc Y N).filter Nat.Prime) χ.character)
          (P / ((χ.modulus : ℝ) * N)) ≤
        C * Real.sqrt (N : ℝ) * (aY.iw.f7 N P χ + aY.iw.primeError N P χ) := by
  obtain ⟨A, hA, hwin⟩ := lP.ayA (1 / 10000) (by norm_num) (by norm_num)
  obtain ⟨B, hB, hg⟩ := aY.Gallagher.alf
  let K0 : ℝ := (34 : ℝ) * (50000 * A + 360 * 11 + 2)
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  refine ⟨Real.sqrt B * K0, mul_pos (Real.sqrt_pos.mpr hB) hK0, ?_⟩
  intro χ N Y P hN hlog hY hYN hKY hP hqP hPN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hq0 : (0 : ℝ) < χ.modulus := Nat.cast_pos.mpr χ.positive
  have hq1 : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have hqN : χ.modulus ≤ N := Nat.cast_le.mp (hqP.trans hPN)
  let H : ℝ := (χ.modulus : ℝ) * N / P
  have hH : 1 ≤ H := (le_div_iff₀ hP0).mpr (by nlinarith)
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hHN : H ≤ (N : ℝ) := (div_le_iff₀ hP0).mpr (by nlinarith)
  have hrad : 1 / H = P / ((χ.modulus : ℝ) * N) := by dsimp [H]; field_simp
  let Z : ℝ := jP.l8 χ (1 / 10000) ((N : ℝ) ^ 6) N H
  let M : ℝ := K0 * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 / H + Z)
  have hZ : 0 ≤ Z := lP.Qb χ (1 / 10000) ((N : ℝ) ^ 6) N H hN0.le hH0.le
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hshort : ∀ u v : ℝ, u ≤ v → v - u ≤ 2 * H →
      ‖∑ i ∈ (univ : Finset (Finset.Ioc Y N)).filter (fun i => u ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ v),
        jP.primeLog i.val * χ.character (i.val : ZMod χ.modulus)‖ ≤ M * H := by
    intro u v _ hwidth
    have hsub : ((Finset.Ioc Y N).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v)) =
        Finset.Ioc (oc.wP Y u) (oc.zG N v) := oc.aOI N Y u v
    have hw :
        ‖∑ n ∈ (Finset.Ioc Y N).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v),
          jP.primeLog n * χ.character (n : ZMod χ.modulus)‖ ≤ M * H := by
      rw [hsub]
      let a := oc.wP Y u
      let b := oc.zG N v
      have haY : Y ≤ a := le_max_left _ _
      have hbN : b ≤ N := min_le_left _ _
      have hlen : (b : ℝ) - a ≤ 3 * H := oc.aIO N Y u v H hH hwidth
      have hB2 : (2 : ℝ) ≤ (N : ℝ) ^ 6 := by
        have hp6 := pow_le_pow_right₀ hN1 (show 1 ≤ 6 by omega)
        simp only [pow_one] at hp6
        exact (show (2 : ℝ) ≤ N by exact_mod_cast hN).trans hp6
      have hM6 : (N : ℝ) ^ 6 + 1 ≤ ((N ^ 6 + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hmodel := hwin χ ((N : ℝ) ^ 6) (N ^ 6 + 1) N Y 11 a b H hB2 hM6 hY hYN hKY haY hbN hH0 hlen
      have herr := lP.aJU χ N hN hqN hlog
      have hpr := lP.akG N hN hlog
      have hcoef : A * jP.nZ χ (1 / 10000) ((N : ℝ) ^ 6) (N ^ 6 + 1) N +
          360 * (11 : ℝ) * H * Z + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
          (50000 * A + 360 * 11 + 2) *
            ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 + H * Z) := by
        have h1 : A * jP.nZ χ (1 / 10000) ((N : ℝ) ^ 6) (N ^ 6 + 1) N ≤
            (50000 * A) * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
          (mul_le_mul_of_nonneg_left herr hA.le).trans_eq (by ring)
        have hp1 : 0 ≤ (50000 * A + 2) * (H * Z) := by positivity
        have hp2 : 0 ≤ (360 * (11 : ℝ)) * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
          positivity
        nlinarith only [h1, hpr, hp1, hp2]
      have htot := mul_le_mul_of_nonneg_left hcoef (by norm_num : (0 : ℝ) ≤ ((3 * 11 + 1 : ℕ) : ℝ))
      refine hmodel.trans (htot.trans ?_)
      apply le_of_eq
      dsimp [K0, M, Z]
      field_simp [hH0.ne']
    simp only [Finset.sum_filter] at hw ⊢
    rw [Finset.sum_coe_sort (Finset.Ioc Y N)
      (fun n : ℕ => if u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v then
        jP.primeLog n * χ.character (n : ZMod χ.modulus) else 0)]
    exact hw
  have hh := hg (ι := Finset.Ioc Y N)
    (fun n => jP.primeLog n.val * χ.character (n.val : ZMod χ.modulus))
    (fun n => (n.val : ℝ)) N H M hN0 hH0 hHN hM
    (fun n => ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.mem_Ioc.mp n.property).2⟩) hshort
  have hg5_le :
      aY.jR.g5 (S_w_char ((Finset.Ioc Y N).filter Nat.Prime) χ.character) (1 / H) ≤
        Real.sqrt B * Real.sqrt (N : ℝ) * M := by
    unfold aY.jR.g5
    simp_rw [norm_S_w_char_eq]
    calc
      Real.sqrt (∫ t in Set.Icc (-(1 / H)) (1 / H),
          ‖∑ n : Finset.Ioc Y N,
            (jP.primeLog n.val * χ.character (n.val : ZMod χ.modulus)) *
              OAI.Ostmann.Vv (-((n.val : ℝ) * t))‖ ^ 2)
          ≤ Real.sqrt (B * (N : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hh
      _ = Real.sqrt B * Real.sqrt (N : ℝ) * M := by
          rw [Real.sqrt_mul (mul_nonneg hB.le hN0.le), Real.sqrt_mul hB.le,
            Real.sqrt_sq_eq_abs, abs_of_nonneg hM]
  have hf7 : aY.iw.f7 N P χ = Z := aY.iw.auE hN0 hP0 χ
  have hpow : (N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 / H =
      (P / (χ.modulus : ℝ)) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have he : (N : ℝ) ^ (2501 / 5000 : ℝ) = (N : ℝ) ^ (-2499 / 5000 : ℝ) * (N : ℝ) := by
      calc
        (N : ℝ) ^ (2501 / 5000 : ℝ) = (N : ℝ) ^ ((-2499 / 5000 : ℝ) + 1) := by congr 1; norm_num
        _ = (N : ℝ) ^ (-2499 / 5000 : ℝ) * (N : ℝ) := by rw [Real.rpow_add hN0, Real.rpow_one]
    rw [he]
    dsimp [H]
    field_simp [hN0.ne', hP0.ne', hq0.ne']
  rw [← hrad]
  calc
    aY.jR.g5 (S_w_char ((Finset.Ioc Y N).filter Nat.Prime) χ.character) (1 / H)
        ≤ Real.sqrt B * Real.sqrt (N : ℝ) * M := hg5_le
    _ = (Real.sqrt B * K0) * Real.sqrt (N : ℝ) *
          (aY.iw.f7 N P χ + aY.iw.primeError N P χ) := by
        dsimp [M, aY.iw.primeError]
        rw [hf7, hpow]
        ring

noncomputable def J_beta (N Y : ℕ) (β : ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc Y N, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) * dS ((n : ℝ) * t)

noncomputable def E_ex (N Y : ℕ)
    (χ₁ : OAI.Ostmann.PrimitiveComplexCharacter) (β₁ : ℝ) (t : ℝ) : ℂ :=
  S_w_char ((Finset.Ioc Y N).filter Nat.Prime) χ₁.character t + J_beta N Y β₁ t

noncomputable def f7_erase (N P : ℝ)
    (χ : OAI.Ostmann.PrimitiveComplexCharacter) (β₁ : ℝ) : ℝ :=
  ∑ ρ ∈ (jP.tA χ (1 / 10000) (N ^ 6)).erase (β₁ : ℂ), aY.iw.g8 N P (χ, ρ)

noncomputable def l8_erase (χ : OAI.Ostmann.PrimitiveComplexCharacter)
    (δ B X H β₁ : ℝ) : ℝ :=
  ∑ ρ ∈ (jP.tA χ δ B).erase (β₁ : ℂ),
    (jP.tq χ ρ : ℝ) * X ^ (ρ.re - 1) * min 1 (X / (H * (1 + |ρ.im|)))

lemma f7_erase_eq_l8_erase {N P : ℝ} (hN : 0 < N) (hP : 0 < P)
    (χ : OAI.Ostmann.PrimitiveComplexCharacter) (β₁ : ℝ) :
    f7_erase N P χ β₁ = l8_erase χ (1 / 10000) (N ^ 6) N ((χ.modulus : ℝ) * N / P) β₁ := by
  unfold f7_erase l8_erase
  apply Finset.sum_congr rfl
  intro ρ _
  have hq : (χ.modulus : ℝ) ≠ 0 := (Nat.cast_pos.mpr χ.positive).ne'
  have ht : 1 + |ρ.im| ≠ 0 := by positivity
  have hc : N / (((χ.modulus : ℝ) * N / P) * (1 + |ρ.im|)) = P / ((χ.modulus : ℝ) * (1 + |ρ.im|)) := by
    field_simp
  dsimp [aY.iw.g8, d7.multiplicity, jP.tq, aY.iw.iF, aY.iw.jI]
  rw [hc]
  ring

lemma l8_erase_nonneg (χ : OAI.Ostmann.PrimitiveComplexCharacter)
    (δ B X H β₁ : ℝ) (hX : 0 ≤ X) (hH : 0 ≤ H) :
    0 ≤ l8_erase χ δ B X H β₁ := by
  apply Finset.sum_nonneg
  intro ρ _
  positivity

lemma density_zero_eq_ofReal {x : ℝ} (hx : 0 < x) (β : ℝ) :
    GoldbachTwistedMellin.density 0 (β : ℂ) x = (((x ^ (β - 1) : ℝ) : ℂ)) := by
  unfold GoldbachTwistedMellin.density GoldbachTwistedMellin.phase
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx.le]

lemma intervalIntegrable_density_zero {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (β : ℝ) :
    IntervalIntegrable (GoldbachTwistedMellin.density 0 (β : ℂ)) volume a b := by
  have heq : Set.EqOn (GoldbachTwistedMellin.density 0 (β : ℂ))
      (fun x : ℝ => (((x ^ (β - 1) : ℝ) : ℂ))) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact density_zero_eq_ofReal (lt_of_lt_of_le ha hx.1) β
  refine (ContinuousOn.intervalIntegrable ?_).congr (heq.symm.mono Set.uIoc_subset_uIcc)
  rw [Set.uIcc_of_le hab]
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  exact (Complex.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_rpow_const x (β - 1) (Or.inl hxpos.ne'))).continuousWithinAt

private lemma sum_Ioc_tele_left (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc a b, (f (n - 1) - f n)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
    ring

private lemma sum_Ioc_tele_right (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc a b, (f n - f (n + 1))) = f (a + 1) - f (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih]
    ring

private lemma continuousOn_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (t : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfn : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma norm_transform_sub_sum_rpow_le {a b : ℕ} {β : ℝ}
    (ha : 1 ≤ a) (hab : a + 1 ≤ b) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ‖GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 (β : ℂ) -
        ∑ n ∈ Finset.Ioc a b, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ)‖ ≤ 2 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have habr : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  rw [GoldbachTwistedMellin.transform_eq_average ha0 habr]
  have hsumC :
      (∑ n ∈ Finset.Ioc a b, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ)) =
        ∫ _u in (0 : ℝ)..1, ∑ n ∈ Finset.Ioc a b, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) := by
    simp
  rw [hsumC]
  have hsplit (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      (∫ x in (a + u)..(b + u), GoldbachTwistedMellin.density 0 (β : ℂ) x) =
        ∑ n ∈ Finset.Ioc a b,
          ∫ x in (((n : ℝ) - 1 + u))..((n : ℝ) + u), GoldbachTwistedMellin.density 0 (β : ℂ) x := by
    have hsplit_aux : ∀ m : ℕ, a ≤ m →
        (∫ x in (a + u)..((m : ℝ) + u), GoldbachTwistedMellin.density 0 (β : ℂ) x) =
          ∑ n ∈ Finset.Ioc a m,
            ∫ x in (((n : ℝ) - 1 + u))..((n : ℝ) + u), GoldbachTwistedMellin.density 0 (β : ℂ) x := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hkpos_nat : 0 < k := by omega
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hkpos_nat
        have hk1 : (a : ℝ) + u ≤ k + u := by linarith [(Nat.cast_le (α := ℝ)).mpr hk]
        have hku : (k : ℝ) + u ≤ (k + 1 : ℕ) + u := by push_cast; linarith
        have hint1 := intervalIntegrable_density_zero (a := (a : ℝ) + u) (b := (k : ℝ) + u)
          (by linarith [ha0, hu.1]) hk1 β
        have hint2 := intervalIntegrable_density_zero (a := (k : ℝ) + u) (b := ((k + 1 : ℕ) : ℝ) + u)
          (by linarith [hkpos, hu.1]) hku β
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ih]
        have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
          ext x
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        rw [hIoc, Finset.sum_insert (by simp)]
        have hsub : ((k + 1 : ℕ) : ℝ) - 1 + u = (k : ℝ) + u := by push_cast; ring
        rw [hsub, add_comm]
    exact hsplit_aux b (by omega)
  have hbound_u (u : ℝ) (hu : u ∈ Set.uIoc (0 : ℝ) 1) :
      ‖(∫ x in (a + u)..(b + u), GoldbachTwistedMellin.density 0 (β : ℂ) x) -
          ∑ n ∈ Finset.Ioc a b, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu01 : 0 ≤ u ∧ u ≤ 1 := ⟨hu.1.le, hu.2⟩
    rw [hsplit u hu01]
    have hconst (n : ℕ) : (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) =
        ∫ _x in (((n : ℝ) - 1 + u))..((n : ℝ) + u), (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_const, show (n : ℝ) + u - ((n : ℝ) - 1 + u) = 1 by ring, one_smul]
    have hdiff :
        (∑ n ∈ Finset.Ioc a b,
            ∫ x in (((n : ℝ) - 1 + u))..((n : ℝ) + u), GoldbachTwistedMellin.density 0 (β : ℂ) x) -
          ∑ n ∈ Finset.Ioc a b, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) =
          ∑ n ∈ Finset.Ioc a b,
            ∫ x in (((n : ℝ) - 1 + u))..((n : ℝ) + u),
              (GoldbachTwistedMellin.density 0 (β : ℂ) x - (((n : ℝ) ^ (β - 1) : ℝ) : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have hna : a + 1 ≤ n := (Finset.mem_Ioc.mp hn).1
      have ha_n : (0 : ℝ) < (n : ℝ) - 1 + u := by
        have hna' : (a : ℝ) + 1 ≤ n := by exact_mod_cast hna
        linarith [ha0, hu01.1]
      have hle : (n : ℝ) - 1 + u ≤ (n : ℝ) + u := by linarith
      have hi1 := intervalIntegrable_density_zero ha_n hle β
      have hi2 : IntervalIntegrable (fun _ : ℝ => (((n : ℝ) ^ (β - 1) : ℝ) : ℂ))
          volume ((n : ℝ) - 1 + u) ((n : ℝ) + u) := intervalIntegrable_const
      nth_rw 1 [hconst n]
      exact (intervalIntegral.integral_sub hi1 hi2).symm
    rw [hdiff]
    have hterm (n : ℕ) (hn : n ∈ Finset.Ioc a b) :
        ‖∫ x in (((n : ℝ) - 1 + u))..((n : ℝ) + u),
            (GoldbachTwistedMellin.density 0 (β : ℂ) x - (((n : ℝ) ^ (β - 1) : ℝ) : ℂ))‖ ≤
          ((n - 1 : ℕ) : ℝ) ^ (β - 1) - ((n + 1 : ℕ) : ℝ) ^ (β - 1) := by
      have hna : a + 1 ≤ n := (Finset.mem_Ioc.mp hn).1
      have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hnp1_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hle : (n : ℝ) - 1 + u ≤ (n : ℝ) + u := by linarith
      apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((n - 1 : ℕ) : ℝ) ^ (β - 1) -
          ((n + 1 : ℕ) : ℝ) ^ (β - 1)) ?_).trans_eq (by
        rw [show |(n : ℝ) + u - ((n : ℝ) - 1 + u)| = 1 by norm_num, mul_one])
      intro x hx
      rw [Set.uIoc_of_le hle] at hx
      have hpos_nm1 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hpos_n : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hxlo : ((n - 1 : ℕ) : ℝ) ≤ x := by linarith [hn_cast, hx.1, hu01.1]
      have hxpos : 0 < x := lt_of_lt_of_le hpos_nm1 hxlo
      have hxhi : x ≤ ((n + 1 : ℕ) : ℝ) := by linarith [hnp1_cast, hx.2, hu01.2]
      have hnlo : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith [hn_cast]
      have hnhi : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith [hnp1_cast]
      rw [density_zero_eq_ofReal hxpos β, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hx1 : x ^ (β - 1) ≤ ((n - 1 : ℕ) : ℝ) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos hpos_nm1 hxlo (show β - 1 ≤ 0 by linarith)
      have hx2 : ((n + 1 : ℕ) : ℝ) ^ (β - 1) ≤ x ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos hxpos hxhi (show β - 1 ≤ 0 by linarith)
      have hn1' : (n : ℝ) ^ (β - 1) ≤ ((n - 1 : ℕ) : ℝ) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos hpos_nm1 hnlo (show β - 1 ≤ 0 by linarith)
      have hn2' : ((n + 1 : ℕ) : ℝ) ^ (β - 1) ≤ (n : ℝ) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos hpos_n hnhi (show β - 1 ≤ 0 by linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have htele :
        (∑ n ∈ Finset.Ioc a b,
            (((n - 1 : ℕ) : ℝ) ^ (β - 1) - ((n + 1 : ℕ) : ℝ) ^ (β - 1))) ≤ 2 := by
      have h1 :
          (∑ n ∈ Finset.Ioc a b,
              (((n - 1 : ℕ) : ℝ) ^ (β - 1) - ((n + 1 : ℕ) : ℝ) ^ (β - 1))) =
            ∑ n ∈ Finset.Ioc a b,
              ((((n - 1 : ℕ) : ℝ) ^ (β - 1) - (n : ℝ) ^ (β - 1)) +
                ((n : ℝ) ^ (β - 1) - ((n + 1 : ℕ) : ℝ) ^ (β - 1))) := by
        apply Finset.sum_congr rfl; intro n _; ring
      rw [h1, Finset.sum_add_distrib]
      have hs1 := sum_Ioc_tele_left a b (by omega) (fun k : ℕ => (k : ℝ) ^ (β - 1))
      have hs2 := sum_Ioc_tele_right a b (by omega) (fun k : ℕ => (k : ℝ) ^ (β - 1))
      rw [hs1, hs2]
      have ha1 : (a : ℝ) ^ (β - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ha) (by linarith)
      have ha2 : ((a + 1 : ℕ) : ℝ) ^ (β - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ a + 1)) (by linarith)
      have hb1 : 0 ≤ (b : ℝ) ^ (β - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hb2 : 0 ≤ ((b + 1 : ℕ) : ℝ) ^ (β - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans htele
  have hi1 : IntervalIntegrable
      (fun u : ℝ => ∫ x in (a + u)..(b + u), GoldbachTwistedMellin.density 0 (β : ℂ) x) volume 0 1 := by
    have hcont : ContinuousOn
        (fun u : ℝ => ∫ x in (a + u)..(b + u), GoldbachTwistedMellin.density 0 (β : ℂ) x) (Set.Icc 0 1) := by
      have hev : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (∫ x in (a + u)..(b + u), GoldbachTwistedMellin.density 0 (β : ℂ) x) =
            ∑ n ∈ Finset.Ioc a b,
              (((((n : ℝ) + u) ^ β - (((n : ℝ) - 1 + u) ^ β)) / β : ℝ) : ℂ) := by
        intro u hu
        rw [hsplit u hu]
        apply Finset.sum_congr rfl
        intro n hn
        have hna : a + 1 ≤ n := (Finset.mem_Ioc.mp hn).1
        have ha_n : 0 < (n : ℝ) - 1 + u := by
          have hna' : (a : ℝ) + 1 ≤ n := by exact_mod_cast hna
          linarith [ha0, hu.1]
        have hle : (n : ℝ) - 1 + u ≤ (n : ℝ) + u := by linarith
        have heq_on : Set.EqOn (GoldbachTwistedMellin.density 0 (β : ℂ))
            (fun x : ℝ => (((x ^ (β - 1) : ℝ) : ℂ))) (Set.uIcc ((n : ℝ) - 1 + u) ((n : ℝ) + u)) := by
          intro x hx
          rw [Set.uIcc_of_le hle] at hx
          exact density_zero_eq_ofReal (lt_of_lt_of_le ha_n hx.1) β
        rw [intervalIntegral.integral_congr heq_on, intervalIntegral.integral_ofReal]
        congr 1
        have heq_rpow :
            (∫ x in ((n : ℝ) - 1 + u)..((n : ℝ) + u), x ^ (β - 1)) =
              (((n : ℝ) + u) ^ β - ((n : ℝ) - 1 + u) ^ β) / β := by
          rw [integral_rpow (Or.inl (by linarith))]
          have hsub1 : β - 1 + 1 = β := by ring
          rw [hsub1]
        rw [heq_rpow]
      have hc_rhs : ContinuousOn
          (fun u : ℝ => ∑ n ∈ Finset.Ioc a b,
            (((((n : ℝ) + u) ^ β - (((n : ℝ) - 1 + u) ^ β)) / β : ℝ) : ℂ)) (Set.Icc 0 1) := by
        apply continuousOn_finset_sum_local
        intro n hn
        have hna : a + 1 ≤ n := (Finset.mem_Ioc.mp hn).1
        have ha_n : ∀ u ∈ Set.Icc (0 : ℝ) 1, (n : ℝ) - 1 + u ≠ 0 := by
          intro u hu
          have hna' : (a : ℝ) + 1 ≤ n := by exact_mod_cast hna
          linarith [ha0, hu.1]
        have hb_n : ∀ u ∈ Set.Icc (0 : ℝ) 1, (n : ℝ) + u ≠ 0 := by
          intro u hu
          have hna' : (a : ℝ) + 1 ≤ n := by exact_mod_cast hna
          linarith [ha0, hu.1]
        refine ContinuousOn.comp Complex.continuous_ofReal.continuousOn ?_ (fun _ _ => Set.mem_univ _)
        refine ContinuousOn.div_const ?_ β
        refine ContinuousOn.sub ?_ ?_
        · intro u hu
          exact ((Real.continuousAt_rpow_const ((n : ℝ) + u) β (Or.inl (hb_n u hu))).comp
            (ContinuousAt.add continuousAt_const continuousAt_id)).continuousWithinAt
        · intro u hu
          exact ((Real.continuousAt_rpow_const ((n : ℝ) - 1 + u) β (Or.inl (ha_n u hu))).comp
            (ContinuousAt.add continuousAt_const continuousAt_id)).continuousWithinAt
      exact hc_rhs.congr hev
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable
      (fun _ : ℝ => ∑ n ∈ Finset.Ioc a b, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ)) volume 0 1 :=
    intervalIntegrable_const
  rw [← intervalIntegral.integral_sub hi1 hi2]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2) hbound_u

lemma window_ex_erase_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ₁ : OAI.Ostmann.PrimitiveComplexCharacter) (B : ℝ) (M a b n : ℕ) (X β₁ : ℝ),
      2 ≤ B → B + 1 ≤ (M : ℝ) → 1 ≤ X → X ≤ (a : ℝ) → (a : ℝ) + 1 ≤ b → (b : ℝ) + 1 ≤ 2 * X →
      b ≤ n → 1 ≤ n →
      χ₁.character ^ 2 = 1 → 3 / 4 < β₁ → β₁ < 1 → χ₁.L (β₁ : ℂ) = 0 →
      analyticOrderNatAt χ₁.L (β₁ : ℂ) = 1 →
      ‖∑ k ∈ Finset.Ioc a b, (jP.primeLog k * χ₁.character (k : ZMod χ₁.modulus) +
          (((k : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))‖ ≤
        C * jP.nZ χ₁ (1 / 10000) B M X +
          40 * ((b : ℝ) - a) * l8_erase χ₁ (1 / 10000) B X ((b : ℝ) - a) β₁ +
          2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) + 2 := by
  obtain ⟨C, hC, hmodel⟩ := GoldbachTwistedMellin.unconditional_zero_model
    (by norm_num : (0 : ℝ) < 1 / 10000) (by norm_num : (1 / 10000 : ℝ) ≤ 1 / 8)
  refine ⟨C, hC, ?_⟩
  intro χ₁ B M a b n X β₁ hB hM hX ha hab hb hbn hn hsq hβlo hβhi hzβ hordβ
  letI : NeZero χ₁.modulus := ⟨χ₁.positive.ne'⟩
  obtain ⟨T, hT, σ, hσ, hh⟩ := hmodel χ₁.modulus χ₁.character B M 0 a b X 0
    hB hM hX ha hab hb (by simp) (by simp)
  have hTpos : 0 < T := by linarith [hT.1]
  have hBpos : 0 < B := by linarith
  have he : X ^ (1 / 2 + 2 * (1 / 10000 : ℝ)) *
      (Goldbach.logHeight χ₁.modulus ((M : ℝ) + 2)) ^ 2 *
      (1 + 2 * (3 + 5 * Real.pi) * Real.sqrt (0 : ℕ) + 20 * (1 + Real.log ((M : ℝ) + 1))) +
      X ^ 4 * (T⁻¹ + (Goldbach.logHeight χ₁.modulus ((M : ℝ) + 2)) ^ 2 / T ^ 2) ≤
      jP.nZ χ₁ (1 / 10000) B M X := by
    unfold jP.nZ
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    push_cast
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · exact inv_anti₀ hBpos hT.1
    · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hBpos.le hT.1 2)
  have hflag : Goldbach.principalFlag χ₁.character = 0 := by
    simp [Goldbach.principalFlag, χ₁.nontrivial]
  simp only [GoldbachTwistedMellin.phase, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    hflag, zero_sub] at hh
  have hmem_box : (β₁ : ℂ) ∈ GoldbachTwistedMellin.boxZeros χ₁.character σ 2 (-T) T := by
    apply (GoldbachTwistedMellin.mem_boxZeros χ₁.character σ 2 (-T) T (β₁ : ℂ)).mpr
    refine ⟨Complex.mem_reProdIm.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · have hσ2 : σ ≤ 1 / 2 + 2 * (1 / 10000 : ℝ) := hσ.2.le
      simp only [Complex.ofReal_re]
      linarith
    · simp only [Complex.ofReal_re]; linarith
    · simp only [Complex.ofReal_im]; linarith [hTpos]
    · simp only [Complex.ofReal_im]; linarith [hTpos]
    · rw [jP.ajm]; exact hzβ
  have hzc :
      GoldbachTwistedMellin.zeroContribution χ₁.character a b 0 σ T =
        GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 (β₁ : ℂ) +
          ∑ ρ ∈ (GoldbachTwistedMellin.boxZeros χ₁.character σ 2 (-T) T).erase (β₁ : ℂ),
            (analyticOrderNatAt (Goldbach.regularizedL χ₁.character) ρ : ℂ) *
              GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 ρ := by
    unfold GoldbachTwistedMellin.zeroContribution
    rw [← Finset.add_sum_erase _ _ hmem_box]
    congr 1
    rw [jP.ajm, hordβ, Nat.cast_one, one_mul]
  have hz_erase :
      ‖GoldbachTwistedMellin.zeroContribution χ₁.character a b 0 σ T -
          GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 (β₁ : ℂ)‖ ≤
        40 * ((b : ℝ) - a) * l8_erase χ₁ (1 / 10000) B X ((b : ℝ) - a) β₁ := by
    rw [hzc, add_sub_cancel_left]
    have hsub :
        (GoldbachTwistedMellin.boxZeros χ₁.character σ 2 (-T) T).erase (β₁ : ℂ) ⊆
          (jP.tA χ₁ (1 / 10000) B).erase (β₁ : ℂ) :=
      Finset.erase_subset_erase _ (jP.aNw χ₁ (1 / 10000) B σ T hσ.1.le hT.2)
    have ha0 : (0 : ℝ) < a := lt_of_lt_of_le (by linarith) ha
    calc
      ‖∑ ρ ∈ (GoldbachTwistedMellin.boxZeros χ₁.character σ 2 (-T) T).erase (β₁ : ℂ),
          (analyticOrderNatAt (Goldbach.regularizedL χ₁.character) ρ : ℂ) *
            GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 ρ‖
          ≤ ∑ ρ ∈ (GoldbachTwistedMellin.boxZeros χ₁.character σ 2 (-T) T).erase (β₁ : ℂ),
              (jP.tq χ₁ ρ : ℝ) * ‖GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 ρ‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
            intro ρ _
            rw [norm_mul, Complex.norm_natCast, jP.ajm]
            rfl
      _ ≤ ∑ ρ ∈ (jP.tA χ₁ (1 / 10000) B).erase (β₁ : ℂ),
            (jP.tq χ₁ ρ : ℝ) * ‖GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 ρ‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ ρ ∈ (jP.tA χ₁ (1 / 10000) B).erase (β₁ : ℂ),
            (jP.tq χ₁ ρ : ℝ) * (40 * ((b : ℝ) - a) * X ^ (ρ.re - 1) *
              min 1 (X / (((b : ℝ) - a) * (1 + |ρ.im|)))) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          have hxd := jP.XD χ₁ (1 / 10000) B ρ (Finset.mem_of_mem_erase hρ)
          have htr := jP.ahT (X := X) (lt_of_lt_of_le zero_lt_one hX) ha hab hb ρ
            (by linarith [hxd.1]) hxd.2.1
          exact mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)
      _ = 40 * ((b : ℝ) - a) * l8_erase χ₁ (1 / 10000) B X ((b : ℝ) - a) β₁ := by
          unfold l8_erase
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ρ _
          ring
  have hp := jP.prime_removal χ₁.character a b n hbn hn 0
  simp only [GoldbachTwistedMellin.phase, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    mul_one] at hp
  have ha_ge1 : 1 ≤ a := by
    have : (1 : ℝ) ≤ a := hX.trans ha
    exact_mod_cast this
  have hab_nat : a + 1 ≤ b := by
    exact_mod_cast hab
  have htr := norm_transform_sub_sum_rpow_le ha_ge1 hab_nat (by linarith) hβhi
  have hrew :
      (∑ k ∈ Finset.Ioc a b, (jP.primeLog k * χ₁.character (k : ZMod χ₁.modulus) +
          (((k : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))) =
        ((∑ k ∈ Finset.Ioc a b, jP.primeLog k * χ₁.character (k : ZMod χ₁.modulus)) -
          ∑ k ∈ Finset.Ioc a b, GoldbachSmoothing.twistedCoefficient χ₁.character k) +
        ((∑ k ∈ Finset.Ioc a b, GoldbachSmoothing.twistedCoefficient χ₁.character k) -
          (-GoldbachTwistedMellin.zeroContribution χ₁.character a b 0 σ T)) -
        (GoldbachTwistedMellin.zeroContribution χ₁.character a b 0 σ T -
          GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 (β₁ : ℂ)) -
        (GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 (β₁ : ℂ) -
          ∑ k ∈ Finset.Ioc a b, (((k : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) := by
    rw [Finset.sum_add_distrib]
    abel
  rw [hrew]
  have hhh := hh.trans (mul_le_mul_of_nonneg_left he hC.le)
  have n1 := norm_sub_le
    (((∑ k ∈ Finset.Ioc a b, jP.primeLog k * χ₁.character (k : ZMod χ₁.modulus)) -
        ∑ k ∈ Finset.Ioc a b, GoldbachSmoothing.twistedCoefficient χ₁.character k) +
      ((∑ k ∈ Finset.Ioc a b, GoldbachSmoothing.twistedCoefficient χ₁.character k) -
        (-GoldbachTwistedMellin.zeroContribution χ₁.character a b 0 σ T)) -
      (GoldbachTwistedMellin.zeroContribution χ₁.character a b 0 σ T -
        GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 (β₁ : ℂ)))
    (GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 (β₁ : ℂ) -
      ∑ k ∈ Finset.Ioc a b, (((k : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))
  have n2 := norm_sub_le
    (((∑ k ∈ Finset.Ioc a b, jP.primeLog k * χ₁.character (k : ZMod χ₁.modulus)) -
        ∑ k ∈ Finset.Ioc a b, GoldbachSmoothing.twistedCoefficient χ₁.character k) +
      ((∑ k ∈ Finset.Ioc a b, GoldbachSmoothing.twistedCoefficient χ₁.character k) -
        (-GoldbachTwistedMellin.zeroContribution χ₁.character a b 0 σ T)))
    (GoldbachTwistedMellin.zeroContribution χ₁.character a b 0 σ T -
      GoldbachTwistedMellin.transform (a : ℝ) (b : ℝ) 0 (β₁ : ℂ))
  have n3 := norm_add_le
    ((∑ k ∈ Finset.Ioc a b, jP.primeLog k * χ₁.character (k : ZMod χ₁.modulus)) -
      ∑ k ∈ Finset.Ioc a b, GoldbachSmoothing.twistedCoefficient χ₁.character k)
    ((∑ k ∈ Finset.Ioc a b, GoldbachSmoothing.twistedCoefficient χ₁.character k) -
      (-GoldbachTwistedMellin.zeroContribution χ₁.character a b 0 σ T))
  linarith only [hhh, hp, hz_erase, htr, n1, n2, n3]

set_option maxHeartbeats 2000000 in
lemma g5_E_ex_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ₁ : OAI.Ostmann.PrimitiveComplexCharacter) (N Y : ℕ) (P β₁ : ℝ),
      2 ≤ N → 1 ≤ Real.log (N : ℝ) → 4 ≤ Y → Y ≤ N → N ≤ 11 * Y →
      1 ≤ P → (χ₁.modulus : ℝ) ≤ P → P ≤ (N : ℝ) →
      χ₁.character ^ 2 = 1 → 3 / 4 < β₁ → β₁ < 1 → χ₁.L (β₁ : ℂ) = 0 →
      analyticOrderNatAt χ₁.L (β₁ : ℂ) = 1 →
      aY.jR.g5 (E_ex N Y χ₁ β₁) (P / ((χ₁.modulus : ℝ) * N)) ≤
        C * Real.sqrt (N : ℝ) * (f7_erase N P χ₁ β₁ + aY.iw.primeError N P χ₁) := by
  obtain ⟨A, hA, hwin0⟩ := window_ex_erase_le
  obtain ⟨B, hB, hg⟩ := aY.Gallagher.alf
  let K0 : ℝ := (34 : ℝ) * (50000 * A + 360 * 11 + 4)
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  refine ⟨Real.sqrt B * K0, mul_pos (Real.sqrt_pos.mpr hB) hK0, ?_⟩
  intro χ₁ N Y P β₁ hN hlog hY hYN hKY hP hqP hPN hsq hβlo hβhi hzβ hordβ
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hq0 : (0 : ℝ) < χ₁.modulus := Nat.cast_pos.mpr χ₁.positive
  have hq1 : (1 : ℝ) ≤ χ₁.modulus := by exact_mod_cast χ₁.positive
  have hqN : χ₁.modulus ≤ N := Nat.cast_le.mp (hqP.trans hPN)
  let H : ℝ := (χ₁.modulus : ℝ) * N / P
  have hH : 1 ≤ H := (le_div_iff₀ hP0).mpr (by nlinarith)
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hHN : H ≤ (N : ℝ) := (div_le_iff₀ hP0).mpr (by nlinarith)
  have hrad : 1 / H = P / ((χ₁.modulus : ℝ) * N) := by dsimp [H]; field_simp
  let Z : ℝ := l8_erase χ₁ (1 / 10000) ((N : ℝ) ^ 6) N H β₁
  let M : ℝ := K0 * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 / H + Z)
  have hZ : 0 ≤ Z := l8_erase_nonneg χ₁ (1 / 10000) ((N : ℝ) ^ 6) N H β₁ hN0.le hH0.le
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hshort : ∀ u v : ℝ, u ≤ v → v - u ≤ 2 * H →
      ‖∑ i ∈ (univ : Finset (Finset.Ioc Y N)).filter (fun i => u ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ v),
        (jP.primeLog i.val * χ₁.character (i.val : ZMod χ₁.modulus) +
          (((i.val : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))‖ ≤ M * H := by
    intro u v _ hwidth
    have hsub : ((Finset.Ioc Y N).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v)) =
        Finset.Ioc (oc.wP Y u) (oc.zG N v) := oc.aOI N Y u v
    have hw :
        ‖∑ n ∈ (Finset.Ioc Y N).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v),
          (jP.primeLog n * χ₁.character (n : ZMod χ₁.modulus) +
            (((n : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))‖ ≤ M * H := by
      rw [hsub]
      let a := oc.wP Y u
      let b := oc.zG N v
      have haY : Y ≤ a := le_max_left _ _
      have hbN : b ≤ N := min_le_left _ _
      have hlen : (b : ℝ) - a ≤ 3 * H := oc.aIO N Y u v H hH hwidth
      have hB2 : (2 : ℝ) ≤ (N : ℝ) ^ 6 := by
        have hp6 := pow_le_pow_right₀ hN1 (show 1 ≤ 6 by omega)
        simp only [pow_one] at hp6
        exact (show (2 : ℝ) ≤ N by exact_mod_cast hN).trans hp6
      have hM6 : (N : ℝ) ^ 6 + 1 ≤ ((N ^ 6 + 1 : ℕ) : ℝ) := by push_cast; rfl
      obtain ⟨hJ, hYJ, hcount⟩ := lP.anu N Y 11 hY hKY
      let J := Y / 2
      let E_box : ℝ := A * jP.nZ χ₁ (1 / 10000) ((N : ℝ) ^ 6) (N ^ 6 + 1) N +
        360 * (11 : ℝ) * H * Z + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + 2
      have herror : 0 ≤ jP.nZ χ₁ (1 / 10000) ((N : ℝ) ^ 6) (N ^ 6 + 1) N :=
        lP.aOE χ₁ (1 / 10000) ((N : ℝ) ^ 6) (N ^ 6 + 1) hN0.le (by positivity)
      have hE : 0 ≤ E_box := by dsimp [E_box]; positivity
      have hbox := lP.alk
        (fun n => jP.primeLog n * χ₁.character (n : ZMod χ₁.modulus) +
          (((n : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))
        a b N J hJ (by dsimp [J]; omega) hbN E_box hE (by
          intro k u1 v1 hk hku huv hvk hau hvb
          have hX1 : 0 < ((k * J : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < k * J)
          have hXn : k * J ≤ N := hku.trans (huv.le.trans (hvb.trans hbN))
          have hv2 : v1 + 1 ≤ 2 * (k * J) := by nlinarith
          have hXu : ((k * J : ℕ) : ℝ) ≤ u1 := by exact_mod_cast hku
          have afM : (u1 : ℝ) + 1 ≤ v1 := by exact_mod_cast (Nat.succ_le_iff.mpr huv)
          have afN : (v1 : ℝ) + 1 ≤ 2 * ((k * J : ℕ) : ℝ) := by exact_mod_cast hv2
          have hXN : ((k * J : ℕ) : ℝ) ≤ N := by exact_mod_cast hXn
          have hJX : J ≤ k * J := by nlinarith
          have zV : (N : ℝ) ≤ (3 * (11 : ℝ)) * ((k * J : ℕ) : ℝ) := by
            have hn_mul : N ≤ 3 * 11 * (k * J) := calc
              N ≤ 11 * Y := hKY
              _ ≤ 11 * (3 * J) := Nat.mul_le_mul_left 11 hYJ
              _ ≤ 11 * (3 * (k * J)) := Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left 3 hJX)
              _ = _ := by ring
            exact_mod_cast hn_mul
          have hl : 0 < (v1 : ℝ) - u1 := by linarith
          have afi : (v1 : ℝ) - u1 ≤ 3 * H := by
            have hu1 : (a : ℝ) ≤ u1 := by exact_mod_cast hau
            have hv1 : (v1 : ℝ) ≤ b := by exact_mod_cast hvb
            linarith
          have hm := hwin0 χ₁ ((N : ℝ) ^ 6) (N ^ 6 + 1) u1 v1 N ((k * J : ℕ) : ℝ) β₁
            hB2 hM6 (by exact_mod_cast (by nlinarith : 1 ≤ k * J)) hXu afM afN (hvb.trans hbN)
            (by omega) hsq hβlo hβhi hzβ hordβ
          have he := lP.aQB χ₁ (1 / 10000) ((N : ℝ) ^ 6) (N ^ 6 + 1) (by norm_num) (by positivity) hX1.le hXN
          have hl8_scale :
              ((v1 : ℝ) - u1) * l8_erase χ₁ (1 / 10000) ((N : ℝ) ^ 6) ((k * J : ℕ) : ℝ) ((v1 : ℝ) - u1) β₁ ≤
                3 * (3 * (11 : ℝ)) * H * Z := by
            change ((v1 : ℝ) - u1) * ∑ ρ ∈ (jP.tA χ₁ (1 / 10000) ((N : ℝ) ^ 6)).erase (β₁ : ℂ), _ ≤
                3 * (3 * (11 : ℝ)) * H *
                  ∑ ρ ∈ (jP.tA χ₁ (1 / 10000) ((N : ℝ) ^ 6)).erase (β₁ : ℂ), _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro ρ hρ
            have hβ : 0 ≤ ρ.re := by
              linarith [(jP.XD χ₁ (1 / 10000) ((N : ℝ) ^ 6) ρ (Finset.mem_of_mem_erase hρ)).1]
            have hp := lP.ak7 hX1 hN0 hXN zV hβ
            have hww := lP.akA hX1.le hXN hl hH0 afi (t := ρ.im)
            have hμ : 0 ≤ (jP.tq χ₁ ρ : ℝ) := Nat.cast_nonneg _
            have hw0 : 0 ≤ ((v1 : ℝ) - u1) * min 1 (((k * J : ℕ) : ℝ) / (((v1 : ℝ) - u1) * (1 + |ρ.im|))) := by
              positivity
            calc
              ((v1 : ℝ) - u1) * ((jP.tq χ₁ ρ : ℝ) * ((k * J : ℕ) : ℝ) ^ (ρ.re - 1) *
                  min 1 (((k * J : ℕ) : ℝ) / (((v1 : ℝ) - u1) * (1 + |ρ.im|))))
                  = ((jP.tq χ₁ ρ : ℝ) * ((k * J : ℕ) : ℝ) ^ (ρ.re - 1)) *
                      (((v1 : ℝ) - u1) * min 1 (((k * J : ℕ) : ℝ) / (((v1 : ℝ) - u1) * (1 + |ρ.im|)))) := by ring
              _ ≤ ((jP.tq χ₁ ρ : ℝ) * ((3 * (11 : ℝ)) * (N : ℝ) ^ (ρ.re - 1))) *
                    (3 * H * min 1 ((N : ℝ) / (H * (1 + |ρ.im|)))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hp hμ) hww hw0 (by positivity)
              _ = _ := by ring
          have heC := mul_le_mul_of_nonneg_left he hA.le
          have h40 := mul_le_mul_of_nonneg_left hl8_scale (by norm_num : (0 : ℝ) ≤ 40)
          dsimp [E_box]
          linarith only [hm, heC, h40])
      have herr := lP.aJU χ₁ N hN hqN hlog
      have hpr := lP.akG N hN hlog
      have h2_le : (2 : ℝ) ≤ 2 * (N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
        have hN_ge : (1 : ℝ) ≤ (N : ℝ) ^ (2501 / 5000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
        have hL_ge : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := one_le_pow₀ hlog
        nlinarith only [hN_ge, hL_ge]
      have hcoef : E_box ≤
          (50000 * A + 360 * 11 + 4) *
            ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 + H * Z) := by
        have h1 : A * jP.nZ χ₁ (1 / 10000) ((N : ℝ) ^ 6) (N ^ 6 + 1) N ≤
            (50000 * A) * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
          (mul_le_mul_of_nonneg_left herr hA.le).trans_eq (by ring)
        have hrhs : (50000 * A + 360 * 11 + 4) *
              ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 + H * Z) =
            (50000 * A) * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) +
              (360 * 11 + 4) * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) +
              360 * (11 : ℝ) * H * Z + (50000 * A + 4) * (H * Z) := by ring
        have h2a : 2 * (N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 +
              2 * (N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 =
            4 * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) := by ring
        have hnz1 : 0 ≤ (360 * 11 : ℝ) * ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) := by positivity
        have hnz2 : 0 ≤ (50000 * A + 4) * (H * Z) := by positivity
        dsimp [E_box]
        rw [hrhs]
        linarith only [h1, hpr, h2_le, h2a, hnz1, hnz2]
      have htot : ((N / J + 1 : ℕ) : ℝ) * E_box ≤
          ((3 * 11 + 1 : ℕ) : ℝ) * ((50000 * A + 360 * 11 + 4) *
            ((N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 + H * Z)) :=
        mul_le_mul (by exact_mod_cast hcount) hcoef hE (by norm_num)
      refine hbox.trans (htot.trans ?_)
      apply le_of_eq
      dsimp [K0, M, Z]
      field_simp [hH0.ne']
    simp only [Finset.sum_filter] at hw ⊢
    rw [Finset.sum_coe_sort (Finset.Ioc Y N)
      (fun n : ℕ => if u ≤ (n : ℝ) ∧ (n : ℝ) ≤ v then
        jP.primeLog n * χ₁.character (n : ZMod χ₁.modulus) + (((n : ℝ) ^ (β₁ - 1) : ℝ) : ℂ) else 0)]
    exact hw
  have hnorm_ex (t : ℝ) :
      ‖E_ex N Y χ₁ β₁ t‖ =
        ‖∑ n : Finset.Ioc Y N,
          (jP.primeLog n.val * χ₁.character (n.val : ZMod χ₁.modulus) +
            (((n.val : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) * OAI.Ostmann.Vv (-((n.val : ℝ) * t))‖ := by
    have hinv : χ₁.character⁻¹ = χ₁.character := by
      ext x
      rw [MulChar.inv_apply_eq_inv']
      have hsq2 : χ₁.character * χ₁.character = 1 := by rwa [← pow_two]
      have hsqx : χ₁.character (x : ZMod χ₁.modulus) * χ₁.character (x : ZMod χ₁.modulus) = 1 := by
        have h0 := congrFun (congrArg DFunLike.coe hsq2) (x : ZMod χ₁.modulus)
        simpa only [MulChar.mul_apply, MulChar.one_apply x.isUnit] using h0
      exact inv_eq_of_mul_eq_one_right hsqx
    have hsum :
        E_ex N Y χ₁ β₁ t =
          ∑ n ∈ Finset.Ioc Y N,
            (jP.primeLog n * χ₁.character (n : ZMod χ₁.modulus) +
              (((n : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) * dS ((n : ℝ) * t) := by
      unfold E_ex S_w_char aY.jR.s7 J_beta
      rw [hinv, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n.Prime
      · simp only [hn, ite_true, wPrime, jP.primeLog]
        ring
      · simp only [hn, ite_false, jP.primeLog, zero_mul, zero_add]
    have hstar_coef (n : ℕ) :
        star (jP.primeLog n * χ₁.character (n : ZMod χ₁.modulus) +
            (((n : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) =
          jP.primeLog n * χ₁.character (n : ZMod χ₁.modulus) +
            (((n : ℝ) ^ (β₁ - 1) : ℝ) : ℂ) := by
      have hlog : star (jP.primeLog n) = jP.primeLog n := by
        unfold jP.primeLog
        split_ifs
        · simp only [Complex.star_def, Complex.conj_ofReal]
        · simp
      have hchi : star (χ₁.character (n : ZMod χ₁.modulus)) =
          χ₁.character (n : ZMod χ₁.modulus) := by
        rw [MulChar.star_apply', hinv]
      simp only [star_add, star_mul, hlog, hchi, Complex.star_def, Complex.conj_ofReal]
      ring
    have he : E_ex N Y χ₁ β₁ t =
        star (∑ n ∈ Finset.Ioc Y N,
          (jP.primeLog n * χ₁.character (n : ZMod χ₁.modulus) +
            (((n : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) * OAI.Ostmann.Vv (-((n : ℝ) * t))) := by
      rw [hsum, star_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [star_mul, hstar_coef]
      change _ = (starRingEnd ℂ) (OAI.Ostmann.Vv (-((n : ℝ) * t))) *
        (jP.primeLog n * χ₁.character (n : ZMod χ₁.modulus) +
          (((n : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))
      rw [OAI.Ostmann.V21x, neg_neg, aY.jR.OH]
      ring
    rw [he, norm_star, Finset.sum_coe_sort (Finset.Ioc Y N)
      (fun n : ℕ => (jP.primeLog n * χ₁.character (n : ZMod χ₁.modulus) +
        (((n : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) * OAI.Ostmann.Vv (-((n : ℝ) * t)))]
  have hh := hg (ι := Finset.Ioc Y N)
    (fun n => jP.primeLog n.val * χ₁.character (n.val : ZMod χ₁.modulus) +
      (((n.val : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))
    (fun n => (n.val : ℝ)) N H M hN0 hH0 hHN hM
    (fun n => ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.mem_Ioc.mp n.property).2⟩) hshort
  have hg5_le : aY.jR.g5 (E_ex N Y χ₁ β₁) (1 / H) ≤ Real.sqrt B * Real.sqrt (N : ℝ) * M := by
    unfold aY.jR.g5
    simp_rw [hnorm_ex]
    calc
      Real.sqrt (∫ t in Set.Icc (-(1 / H)) (1 / H),
          ‖∑ n : Finset.Ioc Y N,
            (jP.primeLog n.val * χ₁.character (n.val : ZMod χ₁.modulus) +
              (((n.val : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) *
              OAI.Ostmann.Vv (-((n.val : ℝ) * t))‖ ^ 2)
          ≤ Real.sqrt (B * (N : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hh
      _ = Real.sqrt B * Real.sqrt (N : ℝ) * M := by
          rw [Real.sqrt_mul (mul_nonneg hB.le hN0.le), Real.sqrt_mul hB.le,
            Real.sqrt_sq_eq_abs, abs_of_nonneg hM]
  have hf7 := f7_erase_eq_l8_erase hN0 hP0 χ₁ β₁
  have hpow : (N : ℝ) ^ (2501 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 / H =
      (P / (χ₁.modulus : ℝ)) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have he : (N : ℝ) ^ (2501 / 5000 : ℝ) = (N : ℝ) ^ (-2499 / 5000 : ℝ) * (N : ℝ) := by
      calc
        (N : ℝ) ^ (2501 / 5000 : ℝ) = (N : ℝ) ^ ((-2499 / 5000 : ℝ) + 1) := by congr 1; norm_num
        _ = (N : ℝ) ^ (-2499 / 5000 : ℝ) * (N : ℝ) := by rw [Real.rpow_add hN0, Real.rpow_one]
    rw [he]
    dsimp [H]
    field_simp [hN0.ne', hP0.ne', hq0.ne']
  rw [← hrad]
  calc
    aY.jR.g5 (E_ex N Y χ₁ β₁) (1 / H) ≤ Real.sqrt B * Real.sqrt (N : ℝ) * M := hg5_le
    _ = (Real.sqrt B * K0) * Real.sqrt (N : ℝ) *
          (f7_erase N P χ₁ β₁ + aY.iw.primeError N P χ₁) := by
        dsimp [M, aY.iw.primeError]
        rw [hf7, hpow]
        ring

lemma continuous_J_beta (N Y : ℕ) (β : ℝ) : Continuous (J_beta N Y β) := by
  unfold J_beta dS
  fun_prop

lemma g5_J_beta_le (N Y : ℕ) {β h : ℝ} (hβ : β ≤ 1) (hh : h ≤ 1 / 2) :
    aY.jR.g5 (J_beta N Y β) h ≤ Real.sqrt (N : ℝ) := by
  have hfull : aY.jR.g5 (J_beta N Y β) (1 / 2) ≤ Real.sqrt (N : ℝ) := by
    unfold aY.jR.g5
    apply Real.sqrt_le_sqrt
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
    have hp : Function.Periodic (fun t : ℝ => ‖J_beta N Y β t‖ ^ 2) 1 := by
      intro t
      dsimp only
      have hJ : J_beta N Y β (t + 1) = J_beta N Y β t := by
        unfold J_beta
        apply Finset.sum_congr rfl
        intro n _
        have hn : dS (n : ℝ) = 1 := by
          simpa only [Int.cast_natCast] using aY.jR.als (n : ℤ)
        rw [mul_add, mul_one, Gd, hn, mul_one]
      rw [hJ]
    have hshift := hp.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
    norm_num at hshift
    rw [hshift]
    have hexp (t : ℝ) : ((‖J_beta N Y β t‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ (Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N),
          (((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) *
            dS ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) := by
      have hnorm2 : ((‖J_beta N Y β t‖ ^ 2 : ℝ) : ℂ) = J_beta N Y β t * star (J_beta N Y β t) := by
        change ((‖J_beta N Y β t‖ ^ 2 : ℝ) : ℂ) = J_beta N Y β t * (starRingEnd ℂ) (J_beta N Y β t)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm2]
      have hstar : star (J_beta N Y β t) =
          ∑ n ∈ Finset.Ioc Y N, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) * dS (-((n : ℝ) * t)) := by
        unfold J_beta
        rw [star_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        have hs : (starRingEnd ℂ) (dS ((n : ℝ) * t)) = dS (-((n : ℝ) * t)) := by
          rw [aY.jR.OH, OAI.Ostmann.V21x, aY.jR.OH]
        rw [hs]
        ring
      rw [hstar]
      unfold J_beta
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      have hmul : dS ((p.1 : ℝ) * t) * dS (-((p.2 : ℝ) * t)) =
          dS ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) := by
        rw [← Gd]
        congr 1
        push_cast
        ring
      rw [show ((((p.1 : ℝ) ^ (β - 1) : ℝ) : ℂ) * dS ((p.1 : ℝ) * t)) *
          ((((p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) * dS (-((p.2 : ℝ) * t))) =
          ((((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ)) *
            (dS ((p.1 : ℝ) * t) * dS (-((p.2 : ℝ) * t))) by
        push_cast; ring, hmul]
    have hintC : (∫ t in (0 : ℝ)..1, ((‖J_beta N Y β t‖ ^ 2 : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Ioc Y N, (((n : ℝ) ^ (β - 1) * (n : ℝ) ^ (β - 1) : ℝ) : ℂ) := by
      simp_rw [hexp]
      rw [intervalIntegral.integral_finsetSum (fun (p : ℕ × ℕ) _ =>
        (show Continuous (fun t : ℝ =>
          (((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) *
            dS ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t)) by
          unfold dS; fun_prop).intervalIntegrable 0 1)]
      have hmode : ∀ p ∈ (Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N),
          (∫ t in (0 : ℝ)..1,
            (((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) *
              dS ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t)) =
            if p.1 = p.2 then
              (((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) else 0 := by
        intro p _
        rw [intervalIntegral.integral_const_mul]
        simp_rw [aY.jR.OH, CX.fourier_mode ((p.1 : ℤ) - (p.2 : ℤ))]
        have hiff : ((p.1 : ℤ) - (p.2 : ℤ) = 0) ↔ p.1 = p.2 := by omega
        simp_rw [hiff]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hmode, ← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p hp q hq heq
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        exact Prod.ext heq (by omega)
      · intro n hn
        exact ⟨(n, n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn, hn⟩, rfl⟩, rfl⟩
      · intro p hp
        rw [(Finset.mem_filter.mp hp).2]
    have hre := congrArg Complex.re hintC
    rw [intervalIntegral.integral_ofReal] at hre
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    calc
      ∑ n ∈ Finset.Ioc Y N, (n : ℝ) ^ (β - 1) * (n : ℝ) ^ (β - 1)
          ≤ ∑ _n ∈ Finset.Ioc Y N, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn1 : (1 : ℝ) ≤ n := by
              exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Ioc.mp hn).1; omega)
            have hn_rpow : (n : ℝ) ^ (β - 1) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (β - 1)]
      _ = ((Finset.Ioc Y N).card : ℝ) := by simp
      _ ≤ (N : ℝ) := by
          exact_mod_cast (show (Finset.Ioc Y N).card ≤ N by rw [Nat.card_Ioc]; omega)
  exact (aY.jR.DB (continuous_J_beta N Y β) hh).trans hfull

/-! ### Part 3.3: Parameterized Siegel Bound, Integral/Series Tails, and 4-Term Lower Bound -/

set_option maxHeartbeats 2000000 in
lemma siegel_beta_lower_eps (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
      χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, β < 1 → χ.LFunction (β : ℂ) = 0 →
        c * (r : ℝ) ^ (-ε) ≤ 1 - β := by
  let ε' : ℝ := ε / 4
  have hε' : 0 < ε' := by dsimp [ε']; linarith
  have hε'1 : ε' ≤ 1 / 4 := by dsimp [ε']; linarith
  obtain ⟨c₁, hc₁, hsiegel⟩ :=
    OAI.LargePrimeGaps.quadratic_siegel (ε := ε') hε' (hε'1.trans (by norm_num))
  obtain ⟨K₁, hK₁, hderiv⟩ :=
    OAI.LargePrimeGaps.LFunction_deriv_norm_small_power (ε := ε') hε' (hε'1.trans (by norm_num))
  let c : ℝ := min (ε' / 2) (c₁ / (K₁ * (3 : ℝ) ^ (2 * ε') * (3 : ℝ) ^ (3 * ε')))
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by positivity) (by positivity)
  refine ⟨c, hc, ?_⟩
  intro r _ χ hprim hχ hχ2 β hβ1 hzero
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr1
  have hrpow_le1 : (r : ℝ) ^ (-ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
  by_cases hβlow : β < 1 - ε' / 2
  · calc
      c * (r : ℝ) ^ (-ε) ≤ (ε' / 2) * 1 :=
        mul_le_mul (min_le_left _ _) hrpow_le1 (by positivity) (by positivity)
      _ ≤ 1 - β := by linarith
  · push Not at hβlow
    have hL1 : c₁ * ((r : ℝ) + 1) ^ (-ε') ≤ ‖χ.LFunction 1‖ :=
      hsiegel r χ hprim hχ hχ2
    let M : ℝ := K₁ * (((r : ℝ) + 2) * 3) ^ (2 * ε')
    have hM0 : 0 < M := by dsimp [M]; positivity
    have hdiff : ∀ x ∈ Set.Icc β 1,
        HasDerivWithinAt (fun t : ℝ => χ.LFunction (t : ℂ)) (deriv χ.LFunction (x : ℂ)) (Set.Icc β 1) x := by
      intro x _
      exact (DirichletCharacter.differentiable_LFunction hχ (x : ℂ)).hasDerivAt.comp_ofReal.hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Icc β 1, ‖deriv χ.LFunction (x : ℂ)‖ ≤ M := by
      intro x hx
      have hre : 1 - ε' / 2 ≤ ((x : ℂ)).re := by rw [Complex.ofReal_re]; linarith [hx.1]
      have hnorm : ‖(x : ℂ)‖ + 2 ≤ 3 := by
        have hx0 : 0 ≤ x := by linarith [hx.1, hε'1]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        linarith [hx.2]
      refine (hderiv r χ hχ (x : ℂ) hre).trans ?_
      dsimp [M]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by positivity)) hK₁.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => χ.LFunction (t : ℂ))
      (f' := fun x : ℝ => deriv χ.LFunction (x : ℂ))
      hdiff hbound (convex_Icc β 1) (Set.left_mem_Icc.mpr hβ1.le) (Set.right_mem_Icc.mpr hβ1.le)
    simp only [Complex.ofReal_one, hzero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hβ1.le)] at hmvt
    have h1 : c₁ * ((r : ℝ) + 2) ^ (-ε') ≤ M * (1 - β) := by
      have hr12 : ((r : ℝ) + 2) ^ (-ε') ≤ ((r : ℝ) + 1) ^ (-ε') :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_left hr12 hc₁.le).trans (hL1.trans hmvt)
    have hr2_le : (r : ℝ) + 2 ≤ 3 * (r : ℝ) := by linarith
    have hpow_comb : ((r : ℝ) + 2) ^ (-(3 * ε')) =
        ((r : ℝ) + 2) ^ (-ε') / ((r : ℝ) + 2) ^ (2 * ε') := by
      rw [← Real.rpow_sub (by positivity)]
      congr 1
      ring
    have hr_cmp : (3 : ℝ) ^ (-(3 * ε')) * (r : ℝ) ^ (-ε) ≤
        ((r : ℝ) + 2) ^ (-(3 * ε')) := by
      calc
        (3 : ℝ) ^ (-(3 * ε')) * (r : ℝ) ^ (-ε)
            ≤ (3 : ℝ) ^ (-(3 * ε')) * (r : ℝ) ^ (-(3 * ε')) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 ?_) (by positivity)
              dsimp [ε']; linarith
        _ = (3 * (r : ℝ)) ^ (-(3 * ε')) :=
              (Real.mul_rpow (by norm_num) hr0.le).symm
        _ ≤ ((r : ℝ) + 2) ^ (-(3 * ε')) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hr2_le (by linarith)
    have hM_eq : M = K₁ * (3 : ℝ) ^ (2 * ε') * ((r : ℝ) + 2) ^ (2 * ε') := by
      dsimp [M]
      rw [Real.mul_rpow (by positivity) (by norm_num)]
      ring
    have hdiv : c₁ * ((r : ℝ) + 2) ^ (-ε') / M ≤ 1 - β :=
      (div_le_iff₀ hM0).mpr (by linarith)
    have hrew : c₁ * ((r : ℝ) + 2) ^ (-ε') / M =
        (c₁ / (K₁ * (3 : ℝ) ^ (2 * ε'))) * ((r : ℝ) + 2) ^ (-(3 * ε')) := by
      rw [hM_eq, hpow_comb]
      field_simp
    calc
      c * (r : ℝ) ^ (-ε)
          ≤ (c₁ / (K₁ * (3 : ℝ) ^ (2 * ε') * (3 : ℝ) ^ (3 * ε'))) * (r : ℝ) ^ (-ε) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (c₁ / (K₁ * (3 : ℝ) ^ (2 * ε'))) * ((3 : ℝ) ^ (-(3 * ε')) * (r : ℝ) ^ (-ε)) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
            have hne1 : K₁ ≠ 0 := hK₁.ne'
            have hne2 : (3 : ℝ) ^ (2 * ε') ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
            have hne3 : (3 : ℝ) ^ (3 * ε') ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
            field_simp [hne1, hne2, hne3]
      _ ≤ (c₁ / (K₁ * (3 : ℝ) ^ (2 * ε'))) * ((r : ℝ) + 2) ^ (-(3 * ε')) :=
            mul_le_mul_of_nonneg_left hr_cmp (by positivity)
      _ = c₁ * ((r : ℝ) + 2) ^ (-ε') / M := hrew.symm
      _ ≤ 1 - β := hdiv

lemma norm_dS_sub_one_ge {t : ℝ} (ht : |t| ≤ 1 / 2) : 4 * |t| ≤ ‖dS t - 1‖ := by
  let θ : ℝ := Real.pi * t
  have hvv : dS t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    rw [aY.jR.OH]
    rfl
  have hfac : Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    have h2 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  have hsin : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * (Real.sin θ : ℂ) * Complex.I := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    simp only [← Complex.ofReal_sin]
    ring
  rw [hvv, hfac, hsin, norm_mul, norm_mul, norm_mul]
  have hnorm_e : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  rw [hnorm_e, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hθ1 : |θ| ≤ Real.pi / 2 := by
    dsimp [θ]
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin hθ0 hθ1
  have habs_sin : Real.sin |θ| = |Real.sin θ| := by
    by_cases hsign : 0 ≤ θ
    · have hle_pi : θ ≤ Real.pi := by
        have : |θ| = θ := abs_of_nonneg hsign
        linarith [hθ1, Real.pi_pos]
      rw [abs_of_nonneg hsign,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hsign hle_pi)]
    · push Not at hsign
      have hpos_neg : 0 ≤ -θ := by linarith
      have hle_pi : -θ ≤ Real.pi := by
        have : |θ| = -θ := abs_of_neg hsign
        linarith [hθ1, Real.pi_pos]
      have hsin_nn : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi hpos_neg hle_pi
      have hneg_sin : Real.sin θ ≤ 0 := by linarith [hsin_nn, Real.sin_neg θ]
      rw [abs_of_neg hsign, Real.sin_neg, abs_of_nonpos hneg_sin]
  rw [habs_sin] at hj
  have h4 : 4 * |t| = 2 * ((2 / Real.pi) * |θ|) := by
    dsimp [θ]
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  linarith

lemma geom_sum_dS_le (Y N : ℕ) {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Ioc Y N, dS ((n : ℝ) * t)‖ ≤ 1 / (2 * |t|) := by
  by_cases hYN : Y < N
  · have hshift : ∀ n : ℕ, dS t * dS ((n : ℝ) * t) = dS (((n + 1 : ℕ) : ℝ) * t) := by
      intro n
      rw [← Gd]
      congr 1
      push_cast
      ring
    have hmul : (dS t - 1) * ∑ n ∈ Finset.Ioc Y N, dS ((n : ℝ) * t) =
        dS (((N + 1 : ℕ) : ℝ) * t) - dS (((Y + 1 : ℕ) : ℝ) * t) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      simp_rw [hshift]
      induction N, hYN using Nat.le_induction with
      | base =>
        have hIoc : Finset.Ioc Y (Y + 1) = {Y + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        rw [hIoc, Finset.sum_singleton, Finset.sum_singleton]
      | succ k hk ih =>
        have hIoc : Finset.Ioc Y (k + 1) = insert (k + 1) (Finset.Ioc Y k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        linear_combination ih
    have hnorm2 : ‖(dS t - 1) * ∑ n ∈ Finset.Ioc Y N, dS ((n : ℝ) * t)‖ ≤ 2 := by
      rw [hmul]
      exact (norm_sub_le _ _).trans (by
        have h1 := (aOg (((N + 1 : ℕ) : ℝ) * t)).le
        have h2 := (aOg (((Y + 1 : ℕ) : ℝ) * t)).le
        linarith)
    rw [norm_mul] at hnorm2
    have h4 : 4 * |t| * ‖∑ n ∈ Finset.Ioc Y N, dS ((n : ℝ) * t)‖ ≤ 2 := by
      calc
        4 * |t| * ‖∑ n ∈ Finset.Ioc Y N, dS ((n : ℝ) * t)‖
            ≤ ‖dS t - 1‖ * ‖∑ n ∈ Finset.Ioc Y N, dS ((n : ℝ) * t)‖ :=
              mul_le_mul_of_nonneg_right (norm_dS_sub_one_ge ht1) (norm_nonneg _)
        _ ≤ 2 := hnorm2
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  · have he : Finset.Ioc Y N = ∅ := Finset.Ioc_eq_empty_of_le (le_of_not_gt hYN)
    rw [he, Finset.sum_empty, norm_zero]
    positivity

lemma norm_J_beta_le (N Y : ℕ) {β t : ℝ} (hβ : β ≤ 1) (ht0 : 0 < |t|) (ht1 : |t| ≤ 1 / 2) :
    ‖J_beta N Y β t‖ ≤ 1 / (2 * |t|) := by
  by_cases hYN : Y < N
  · let T : ℕ → ℂ := fun k => ∑ m ∈ Finset.Ioc Y k, dS ((m : ℝ) * t)
    have hT : ∀ k, ‖T k‖ ≤ 1 / (2 * |t|) := fun k => geom_sum_dS_le Y k ht0 ht1
    have hpart : ∀ k : ℕ, Y < k →
        J_beta k Y β t = (((k : ℝ) ^ (β - 1) : ℝ) : ℂ) * T k +
          ∑ m ∈ Finset.Ioc Y (k - 1),
            ((((m : ℝ) ^ (β - 1) - ((m + 1 : ℕ) : ℝ) ^ (β - 1) : ℝ) : ℂ)) * T m := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have hIoc1 : Finset.Ioc Y (Y + 1) = {Y + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        have hIoc0 : Finset.Ioc Y Y = ∅ := Finset.Ioc_self Y
        unfold J_beta
        rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, hIoc0, Finset.sum_empty, add_zero, hIoc1, Finset.sum_singleton]
        dsimp [T]
        rw [hIoc1, Finset.sum_singleton]
      | succ m hm ih =>
        have hIoc1 : Finset.Ioc Y (m + 1) = insert (m + 1) (Finset.Ioc Y m) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIoc2 : Finset.Ioc Y m = insert m (Finset.Ioc Y (m - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hJm : J_beta (m + 1) Y β t = J_beta m Y β t +
            ((((m + 1 : ℕ) : ℝ) ^ (β - 1) : ℝ) : ℂ) * dS (((m + 1 : ℕ) : ℝ) * t) := by
          unfold J_beta
          rw [hIoc1, Finset.sum_insert (by simp), add_comm]
        have hTm : T (m + 1) - T m = dS (((m + 1 : ℕ) : ℝ) * t) := by
          dsimp [T]
          rw [hIoc1, Finset.sum_insert (by simp)]
          ring
        rw [hJm, ih, Nat.add_sub_cancel, hIoc2, Finset.sum_insert (by simp; omega), ← hTm]
        push_cast
        ring
    rw [hpart N hYN]
    have hcoeff : ∀ m ∈ Finset.Ioc Y (N - 1),
        0 ≤ (m : ℝ) ^ (β - 1) - ((m + 1 : ℕ) : ℝ) ^ (β - 1) := by
      intro m hm
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hm).1; omega : 0 < m)
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hpow : ((m + 1 : ℕ) : ℝ) ^ (β - 1) ≤ (m : ℝ) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos hmpos hle (show β - 1 ≤ 0 by linarith)
      linarith
    have htele := sum_Ioc_tele_right Y (N - 1) (by omega) (fun m : ℕ => (m : ℝ) ^ (β - 1))
    have hN1 : (0 : ℝ) ≤ (N : ℝ) ^ (β - 1) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hNsub : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
    calc
      ‖(((N : ℝ) ^ (β - 1) : ℝ) : ℂ) * T N +
          ∑ m ∈ Finset.Ioc Y (N - 1),
            ((((m : ℝ) ^ (β - 1) - ((m + 1 : ℕ) : ℝ) ^ (β - 1) : ℝ) : ℂ)) * T m‖
          ≤ ‖(((N : ℝ) ^ (β - 1) : ℝ) : ℂ) * T N‖ +
            ∑ m ∈ Finset.Ioc Y (N - 1),
              ‖((((m : ℝ) ^ (β - 1) - ((m + 1 : ℕ) : ℝ) ^ (β - 1) : ℝ) : ℂ)) * T m‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ (N : ℝ) ^ (β - 1) * (1 / (2 * |t|)) +
            ∑ m ∈ Finset.Ioc Y (N - 1),
              ((m : ℝ) ^ (β - 1) - ((m + 1 : ℕ) : ℝ) ^ (β - 1)) * (1 / (2 * |t|)) := by
            apply add_le_add
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN1]
              exact mul_le_mul_of_nonneg_left (hT N) hN1
            · apply Finset.sum_le_sum
              intro m hm
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcoeff m hm)]
              exact mul_le_mul_of_nonneg_left (hT m) (hcoeff m hm)
      _ = ((N : ℝ) ^ (β - 1) + ∑ m ∈ Finset.Ioc Y (N - 1),
            ((m : ℝ) ^ (β - 1) - ((m + 1 : ℕ) : ℝ) ^ (β - 1))) * (1 / (2 * |t|)) := by
            rw [← Finset.sum_mul, add_mul]
      _ = ((Y + 1 : ℕ) : ℝ) ^ (β - 1) * (1 / (2 * |t|)) := by
            rw [htele, hNsub]
            ring
      _ ≤ 1 * (1 / (2 * |t|)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact Real.rpow_le_one_of_one_le_of_nonpos
              (by exact_mod_cast (by omega : 1 ≤ Y + 1)) (show β - 1 ≤ 0 by linarith)
      _ = 1 / (2 * |t|) := one_mul _
  · have he : Finset.Ioc Y N = ∅ := Finset.Ioc_eq_empty_of_le (le_of_not_gt hYN)
    unfold J_beta
    rw [he, Finset.sum_empty, norm_zero]
    positivity

lemma integral_tail_J_beta_sq_le (N Y : ℕ) {β h : ℝ}
    (hβ : β ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 2) :
    (∫ t in (-(1 / 2 : ℝ))..(-h), ‖J_beta N Y β t‖ ^ 2) +
      (∫ t in h..(1 / 2 : ℝ), ‖J_beta N Y β t‖ ^ 2) ≤ 1 / (2 * h) := by
  have hcont : Continuous (fun t : ℝ => ‖J_beta N Y β t‖ ^ 2) :=
    ((continuous_J_beta N Y β).norm).pow 2
  have hpos_int : (∫ t in h..(1 / 2 : ℝ), ‖J_beta N Y β t‖ ^ 2) ≤ 1 / (4 * h) := by
    have hnot0 : (0 : ℝ) ∉ Set.uIcc h (1 / 2) := by
      rw [Set.uIcc_of_le hh1]
      intro hmem; linarith [hmem.1]
    have hi_inv : IntervalIntegrable (fun t : ℝ => (1 / 4 : ℝ) * t ^ (-2 : ℤ)) volume h (1 / 2) :=
      (intervalIntegral.intervalIntegrable_zpow (Or.inr hnot0)).const_mul (1 / 4 : ℝ)
    have hmono : (∫ t in h..(1 / 2 : ℝ), ‖J_beta N Y β t‖ ^ 2) ≤
        ∫ t in h..(1 / 2 : ℝ), (1 / 4 : ℝ) * t ^ (-2 : ℤ) := by
      apply intervalIntegral.integral_mono_on hh1 (hcont.intervalIntegrable _ _) hi_inv
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hh ht.1
      have hnb := norm_J_beta_le N Y hβ (by rw [abs_of_pos ht0]; exact ht0)
        (by rw [abs_of_pos ht0]; exact ht.2)
      rw [abs_of_pos ht0] at hnb
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnb 2
      have heq : (1 / (2 * t)) ^ 2 = (1 / 4 : ℝ) * t ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_two]; ring
      exact hsq.trans_eq heq
    have hcalc : (∫ t in h..(1 / 2 : ℝ), (1 / 4 : ℝ) * t ^ (-2 : ℤ)) = (1 / 4 : ℝ) * (h⁻¹ - 2) := by
      rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by decide, hnot0⟩)]
      norm_num
      ring
    have hle : (1 / 4 : ℝ) * (h⁻¹ - 2) ≤ 1 / (4 * h) := by
      rw [show (1 / (4 * h) : ℝ) = (1 / 4 : ℝ) * h⁻¹ by ring]
      linarith
    exact hmono.trans (hcalc ▸ hle)
  have hneg_int : (∫ t in (-(1 / 2 : ℝ))..(-h), ‖J_beta N Y β t‖ ^ 2) ≤ 1 / (4 * h) := by
    have hle_neg : -(1 / 2 : ℝ) ≤ -h := by linarith
    have hnot0 : (0 : ℝ) ∉ Set.uIcc (-(1 / 2 : ℝ)) (-h) := by
      rw [Set.uIcc_of_le hle_neg]
      intro hmem; linarith [hmem.2]
    have hi_inv : IntervalIntegrable (fun t : ℝ => (1 / 4 : ℝ) * t ^ (-2 : ℤ)) volume (-(1 / 2 : ℝ)) (-h) :=
      (intervalIntegral.intervalIntegrable_zpow (Or.inr hnot0)).const_mul (1 / 4 : ℝ)
    have hmono : (∫ t in (-(1 / 2 : ℝ))..(-h), ‖J_beta N Y β t‖ ^ 2) ≤
        ∫ t in (-(1 / 2 : ℝ))..(-h), (1 / 4 : ℝ) * t ^ (-2 : ℤ) := by
      apply intervalIntegral.integral_mono_on hle_neg (hcont.intervalIntegrable _ _) hi_inv
      intro t ht
      have ht0 : t < 0 := lt_of_le_of_lt ht.2 (by linarith)
      have habs : |t| = -t := abs_of_neg ht0
      have hnb := norm_J_beta_le N Y hβ (by rw [habs]; linarith)
        (by rw [habs]; linarith [ht.1])
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnb 2
      have heq : (1 / (2 * |t|)) ^ 2 = (1 / 4 : ℝ) * t ^ (-2 : ℤ) := by
        rw [habs, zpow_neg, zpow_two]; ring
      exact hsq.trans_eq heq
    have hcalc : (∫ t in (-(1 / 2 : ℝ))..(-h), (1 / 4 : ℝ) * t ^ (-2 : ℤ)) =
        (1 / 4 : ℝ) * (h⁻¹ - 2) := by
      rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by decide, hnot0⟩)]
      norm_num [inv_neg]
      ring
    have hle : (1 / 4 : ℝ) * (h⁻¹ - 2) ≤ 1 / (4 * h) := by
      rw [show (1 / (4 * h) : ℝ) = (1 / 4 : ℝ) * h⁻¹ by ring]
      linarith
    exact hmono.trans (hcalc ▸ hle)
  have hsum : 1 / (4 * h) + 1 / (4 * h) = 1 / (2 * h) := by ring
  linarith only [hpos_int, hneg_int, hsum]

noncomputable def I_1_beta (N Y : ℕ) (β : ℝ) (m : ℕ) : ℂ :=
  ∑ p ∈ ((Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N)).filter (fun p => p.1 + p.2 = m),
    (((p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ)

noncomputable def I_beta_beta (N Y : ℕ) (β : ℝ) (m : ℕ) : ℂ :=
  ∑ p ∈ ((Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N)).filter (fun p => p.1 + p.2 = m),
    (((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ)

lemma norm_I_1_beta_le (N Y : ℕ) {β : ℝ} (hβ : β ≤ 1) (m : ℕ) (hm : m ≤ N) :
    ‖I_1_beta N Y β m‖ ≤ (N : ℝ) := by
  unfold I_1_beta
  calc
    ‖∑ p ∈ ((Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N)).filter (fun p => p.1 + p.2 = m),
        (((p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ)‖
        ≤ ∑ p ∈ ((Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N)).filter (fun p => p.1 + p.2 = m),
            ‖(((p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ ((Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N)).filter (fun p => p.1 + p.2 = m), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 := Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          have hp2_1 : (1 : ℝ) ≤ p.2 := by exact_mod_cast (by omega : 1 ≤ p.2)
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
          exact Real.rpow_le_one_of_one_le_of_nonpos hp2_1 (by linarith)
    _ = (CX.l6 N Y m : ℝ) := by simp [CX.l6]
    _ ≤ (N : ℝ) := by
          rw [CX.alo N Y m hm]
          exact_mod_cast (Nat.sub_le m (2 * Y + 1)).trans hm

lemma norm_I_beta_beta_le (N Y : ℕ) {β : ℝ} (hβ : β ≤ 1) (m : ℕ) (hm : m ≤ N) :
    ‖I_beta_beta N Y β m‖ ≤ (N : ℝ) := by
  unfold I_beta_beta
  calc
    ‖∑ p ∈ ((Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N)).filter (fun p => p.1 + p.2 = m),
        (((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ)‖
        ≤ ∑ p ∈ ((Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N)).filter (fun p => p.1 + p.2 = m),
            ‖(((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ ((Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N)).filter (fun p => p.1 + p.2 = m), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have hp1_1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hp_prod.1).1; omega : 1 ≤ p.1)
          have hp2_1 : (1 : ℝ) ≤ p.2 := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hp_prod.2).1; omega : 1 ≤ p.2)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
          exact mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hp1_1 (show β - 1 ≤ 0 by linarith))
            (Real.rpow_le_one_of_one_le_of_nonpos hp2_1 (show β - 1 ≤ 0 by linarith))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_one |>.trans_eq (mul_one 1)
    _ = (CX.l6 N Y m : ℝ) := by simp [CX.l6]
    _ ≤ (N : ℝ) := by
          rw [CX.alo N Y m hm]
          exact_mod_cast (Nat.sub_le m (2 * Y + 1)).trans hm

lemma norm_int_J1_Jbeta_sub_le (N Y : ℕ) {β h : ℝ} (m : ℕ)
    (hβ : β ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 2) :
    ‖(∫ t in Set.Icc (-h) h, CX.jW N Y t * J_beta N Y β t * dS (-(m : ℝ) * t)) -
        I_1_beta N Y β m‖ ≤ 1 / (2 * h) := by
  let F : ℝ → ℂ := fun t => CX.jW N Y t * J_beta N Y β t * dS (-(m : ℝ) * t)
  have hFc : Continuous F :=
    ((CX.NV N Y).mul (continuous_J_beta N Y β)).mul (by unfold dS; fun_prop)
  have hpF : Function.Periodic F 1 := by
    intro t
    dsimp [F]
    have hJ : J_beta N Y β (t + 1) = J_beta N Y β t := by
      unfold J_beta
      apply Finset.sum_congr rfl
      intro n _
      have hn : dS (n : ℝ) = 1 := by simpa only [Int.cast_natCast] using aY.jR.als (n : ℤ)
      rw [mul_add, mul_one, Gd, hn, mul_one]
    have hm : dS (-(m : ℝ)) = 1 := by simpa only [Int.cast_neg, Int.cast_natCast] using aY.jR.als (-(m : ℤ))
    rw [CX.ajd N Y t, hJ, mul_add, mul_one, Gd, hm, mul_one]
  have hshift := hpF.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  norm_num at hshift
  have hfull : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), F t) = I_1_beta N Y β m := by
    rw [hshift]
    have hexp (t : ℝ) : F t =
        ∑ p ∈ (Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N),
          (((p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) * dS (((((p.1 + p.2 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
      dsimp [F]
      unfold CX.jW J_beta
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      simp_rw [aY.jR.OH]
      rw [mul_comm ((((p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ)) (OAI.Ostmann.Vv ((p.2 : ℝ) * t)),
        ← mul_assoc, mul_assoc (OAI.Ostmann.Vv ((p.1 : ℝ) * t) * OAI.Ostmann.Vv ((p.2 : ℝ) * t)),
        mul_comm (OAI.Ostmann.Vv ((p.1 : ℝ) * t) * OAI.Ostmann.Vv ((p.2 : ℝ) * t))]
      simp_rw [mul_assoc]
      rw [← OAI.Ostmann.V1t4, ← OAI.Ostmann.V1t4]
      congr 2
      push_cast
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum (fun (p : ℕ × ℕ) _ =>
      (show Continuous (fun t : ℝ => (((p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) *
        dS (((((p.1 + p.2 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) by
        unfold dS; fun_prop).intervalIntegrable 0 1)]
    have hmode : ∀ p ∈ (Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N),
        (∫ t in (0 : ℝ)..1,
          (((p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) * dS (((((p.1 + p.2 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) =
          if p.1 + p.2 = m then (((p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) else 0 := by
      intro p _
      rw [intervalIntegral.integral_const_mul]
      simp_rw [aY.jR.OH, CX.fourier_mode (((p.1 + p.2 : ℕ) : ℤ) - (m : ℤ))]
      have hiff : (((p.1 + p.2 : ℕ) : ℤ) - (m : ℤ) = 0) ↔ p.1 + p.2 = m := by omega
      simp_rw [hiff]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hmode, ← Finset.sum_filter]
    rfl
  rw [← hfull, norm_sub_rev, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  have hadd : (∫ t in (-(1 / 2 : ℝ))..(-h), F t) + (∫ t in (-h)..h, F t) +
      (∫ t in h..(1 / 2 : ℝ), F t) = ∫ t in (-(1 / 2 : ℝ))..(1 / 2), F t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)]
  have heq : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), F t) - (∫ t in (-h)..h, F t) =
      (∫ t in (-(1 / 2 : ℝ))..(-h), F t) + (∫ t in h..(1 / 2 : ℝ), F t) := by
    rw [← hadd]; abel
  rw [heq]
  let G1 : ℝ → ℝ := fun t => ‖CX.jW N Y t‖ ^ 2
  let G2 : ℝ → ℝ := fun t => ‖J_beta N Y β t‖ ^ 2
  have hG1 : Continuous G1 := (CX.NV N Y).norm.pow 2
  have hG2 : Continuous G2 := (continuous_J_beta N Y β).norm.pow 2
  have hnorm_F : ∀ t : ℝ, ‖F t‖ ≤ (G1 t + G2 t) / 2 := by
    intro t
    dsimp [F, G1, G2]
    rw [norm_mul, norm_mul]
    have hds : ‖dS (-(m : ℝ) * t)‖ = 1 := aOg _
    rw [hds, mul_one]
    nlinarith [sq_nonneg (‖CX.jW N Y t‖ - ‖J_beta N Y β t‖)]
  have hleft : ‖∫ t in (-(1 / 2 : ℝ))..(-h), F t‖ ≤
      ((∫ t in (-(1 / 2 : ℝ))..(-h), G1 t) + ∫ t in (-(1 / 2 : ℝ))..(-h), G2 t) / 2 := by
    have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := F) (by linarith : -(1 / 2 : ℝ) ≤ -h)
    have hG12 : Continuous (fun t => (G1 t + G2 t) / 2) := (hG1.add hG2).div_const 2
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -(1 / 2 : ℝ) ≤ -h)
      (hFc.norm.intervalIntegrable _ _) (hG12.intervalIntegrable _ _)
      (fun t _ => hnorm_F t)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hG1.intervalIntegrable _ _) (hG2.intervalIntegrable _ _)] at hm
    exact hn.trans hm
  have hright : ‖∫ t in h..(1 / 2 : ℝ), F t‖ ≤
      ((∫ t in h..(1 / 2 : ℝ), G1 t) + ∫ t in h..(1 / 2 : ℝ), G2 t) / 2 := by
    have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := F) hh1
    have hG12 : Continuous (fun t => (G1 t + G2 t) / 2) := (hG1.add hG2).div_const 2
    have hm := intervalIntegral.integral_mono_on (μ := volume) hh1
      (hFc.norm.intervalIntegrable _ _) (hG12.intervalIntegrable _ _)
      (fun t _ => hnorm_F t)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hG1.intervalIntegrable _ _) (hG2.intervalIntegrable _ _)] at hm
    exact hn.trans hm
  have hG1_add : (∫ t in (-(1 / 2 : ℝ))..(-h), G1 t) + (∫ t in (-h)..h, G1 t) +
      (∫ t in h..(1 / 2 : ℝ), G1 t) = ∫ t in (-(1 / 2 : ℝ))..(1 / 2), G1 t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hG1.intervalIntegrable _ _) (hG1.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hG1.intervalIntegrable _ _) (hG1.intervalIntegrable _ _)]
  have hwhole : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), G1 t) = ((N - Y : ℕ) : ℝ) := CX.apv N Y
  have hmass1 : (∫ t in (-(1 / 2 : ℝ))..(-h), G1 t) + (∫ t in h..(1 / 2 : ℝ), G1 t) ≤ 1 / (2 * h) := by
    have hqp := (CX.QP N Y hh hh1).2
    change ((N - Y : ℕ) : ℝ) - (∫ t in (-h)..h, G1 t) ≤ 1 / (2 * h) at hqp
    rw [hwhole] at hG1_add
    linarith only [hG1_add, hqp]
  have hmass2 := integral_tail_J_beta_sq_le N Y hβ hh hh1
  calc
    ‖(∫ t in (-(1 / 2 : ℝ))..(-h), F t) + (∫ t in h..(1 / 2 : ℝ), F t)‖
        ≤ ‖∫ t in (-(1 / 2 : ℝ))..(-h), F t‖ + ‖∫ t in h..(1 / 2 : ℝ), F t‖ := norm_add_le _ _
    _ ≤ ((∫ t in (-(1 / 2 : ℝ))..(-h), G1 t) + ∫ t in (-(1 / 2 : ℝ))..(-h), G2 t) / 2 +
          ((∫ t in h..(1 / 2 : ℝ), G1 t) + ∫ t in h..(1 / 2 : ℝ), G2 t) / 2 := add_le_add hleft hright
    _ = (((∫ t in (-(1 / 2 : ℝ))..(-h), G1 t) + (∫ t in h..(1 / 2 : ℝ), G1 t)) +
          ((∫ t in (-(1 / 2 : ℝ))..(-h), G2 t) + (∫ t in h..(1 / 2 : ℝ), G2 t))) / 2 := by ring
    _ ≤ (1 / (2 * h) + 1 / (2 * h)) / 2 := by linarith only [hmass1, hmass2]
    _ = 1 / (2 * h) := by ring

lemma norm_int_Jbeta_sq_sub_le (N Y : ℕ) {β h : ℝ} (m : ℕ)
    (hβ : β ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 2) :
    ‖(∫ t in Set.Icc (-h) h, J_beta N Y β t ^ 2 * dS (-(m : ℝ) * t)) -
        I_beta_beta N Y β m‖ ≤ 1 / (2 * h) := by
  let F : ℝ → ℂ := fun t => J_beta N Y β t ^ 2 * dS (-(m : ℝ) * t)
  have hFc : Continuous F := ((continuous_J_beta N Y β).pow 2).mul (by unfold dS; fun_prop)
  have hpF : Function.Periodic F 1 := by
    intro t
    dsimp [F]
    have hJ : J_beta N Y β (t + 1) = J_beta N Y β t := by
      unfold J_beta
      apply Finset.sum_congr rfl
      intro n _
      have hn : dS (n : ℝ) = 1 := by simpa only [Int.cast_natCast] using aY.jR.als (n : ℤ)
      rw [mul_add, mul_one, Gd, hn, mul_one]
    have hm : dS (-(m : ℝ)) = 1 := by simpa only [Int.cast_neg, Int.cast_natCast] using aY.jR.als (-(m : ℤ))
    rw [hJ, mul_add, mul_one, Gd, hm, mul_one]
  have hshift := hpF.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  norm_num at hshift
  have hfull : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), F t) = I_beta_beta N Y β m := by
    rw [hshift]
    have hexp (t : ℝ) : F t =
        ∑ p ∈ (Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N),
          (((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) *
            dS (((((p.1 + p.2 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
      dsimp [F]
      unfold J_beta
      rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      have ha : ((((p.1 : ℝ) ^ (β - 1) : ℝ) : ℂ) * dS ((p.1 : ℝ) * t)) *
          ((((p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) * dS ((p.2 : ℝ) * t)) * dS (-(m : ℝ) * t) =
          ((((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ)) *
            (dS ((p.1 : ℝ) * t) * dS ((p.2 : ℝ) * t) * dS (-(m : ℝ) * t)) := by
        push_cast; ring
      rw [ha, ← Gd, ← Gd]
      congr 2
      push_cast
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum (fun (p : ℕ × ℕ) _ =>
      (show Continuous (fun t : ℝ => (((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) *
        dS (((((p.1 + p.2 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) by
        unfold dS; fun_prop).intervalIntegrable 0 1)]
    have hmode : ∀ p ∈ (Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N),
        (∫ t in (0 : ℝ)..1,
          (((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) *
            dS (((((p.1 + p.2 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) =
          if p.1 + p.2 = m then
            (((p.1 : ℝ) ^ (β - 1) * (p.2 : ℝ) ^ (β - 1) : ℝ) : ℂ) else 0 := by
      intro p _
      rw [intervalIntegral.integral_const_mul]
      simp_rw [aY.jR.OH, CX.fourier_mode (((p.1 + p.2 : ℕ) : ℤ) - (m : ℤ))]
      have hiff : (((p.1 + p.2 : ℕ) : ℤ) - (m : ℤ) = 0) ↔ p.1 + p.2 = m := by omega
      simp_rw [hiff]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hmode, ← Finset.sum_filter]
    rfl
  rw [← hfull, norm_sub_rev, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  have hadd : (∫ t in (-(1 / 2 : ℝ))..(-h), F t) + (∫ t in (-h)..h, F t) +
      (∫ t in h..(1 / 2 : ℝ), F t) = ∫ t in (-(1 / 2 : ℝ))..(1 / 2), F t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)]
  have heq : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), F t) - (∫ t in (-h)..h, F t) =
      (∫ t in (-(1 / 2 : ℝ))..(-h), F t) + (∫ t in h..(1 / 2 : ℝ), F t) := by
    rw [← hadd]; abel
  rw [heq]
  have hnorm_F : ∀ t : ℝ, ‖F t‖ = ‖J_beta N Y β t‖ ^ 2 := by
    intro t
    dsimp [F]
    have hds : ‖dS (-(m : ℝ) * t)‖ = 1 := aOg _
    rw [norm_mul, norm_pow, hds, mul_one]
  have hleft : ‖∫ t in (-(1 / 2 : ℝ))..(-h), F t‖ ≤
      ∫ t in (-(1 / 2 : ℝ))..(-h), ‖J_beta N Y β t‖ ^ 2 := by
    have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := F) (by linarith : -(1 / 2 : ℝ) ≤ -h)
    simpa only [hnorm_F] using hn
  have hright : ‖∫ t in h..(1 / 2 : ℝ), F t‖ ≤
      ∫ t in h..(1 / 2 : ℝ), ‖J_beta N Y β t‖ ^ 2 := by
    have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := F) hh1
    simpa only [hnorm_F] using hn
  exact ((norm_add_le _ _).trans (add_le_add hleft hright)).trans
    (integral_tail_J_beta_sq_le N Y hβ hh hh1)

lemma norm_series_le_c8 {r s : ℕ} [NeZero r] [NeZero s]
    {α : DirichletCharacter ℂ r} {β : DirichletCharacter ℂ s}
    (hα : α.IsPrimitive) (hβ : β.IsPrimitive) (m : ℕ) (hm : 0 < m) (he : Even m) :
    ‖aY.qL.series α β m‖ ≤ aY.d5.c8 m := by
  let L := Nat.lcm r s
  letI : NeZero L := ⟨(Nat.lcm_pos (NeZero.pos r) (NeZero.pos s)).ne'⟩
  have hr : r ∣ L := Nat.dvd_lcm_left r s
  have hs : s ∣ L := Nat.dvd_lcm_right r s
  have hid := aY.vh.AH hα hβ hr hs m hm
  have hle : ‖aY.vh.J (DirichletCharacter.changeLevel hr α)
      (DirichletCharacter.changeLevel hs β) (m : ZMod L)‖ ≤
      ‖aY.vh.J (1 : DirichletCharacter ℂ L) 1 (m : ZMod L)‖ := by
    rw [aY.vh.Qg (m : ZMod L), Complex.norm_natCast]
    unfold aY.vh.J
    calc
      ‖∑ x : ZMod L, DirichletCharacter.changeLevel hr α x *
          DirichletCharacter.changeLevel hs β ((m : ZMod L) - x)‖
          = ‖∑ x ∈ Finset.univ.filter (aY.vh.admissible (m : ZMod L)),
              DirichletCharacter.changeLevel hr α x *
                DirichletCharacter.changeLevel hs β ((m : ZMod L) - x)‖ := by
            congr 1
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro x _ hnot
            by_cases hu : IsUnit x
            · have hv : ¬ IsUnit ((m : ZMod L) - x) :=
                fun hv => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩)
              rw [MulChar.map_nonunit _ hv, mul_zero]
            · rw [MulChar.map_nonunit _ hu, zero_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter (aY.vh.admissible (m : ZMod L)),
            ‖DirichletCharacter.changeLevel hr α x *
              DirichletCharacter.changeLevel hs β ((m : ZMod L) - x)‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ Finset.univ.filter (aY.vh.admissible (m : ZMod L)), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            have hadm := (Finset.mem_filter.mp hx).2
            have h1 : ‖DirichletCharacter.changeLevel hr α x‖ = 1 := by
              simpa only [hadm.1.unit_spec] using DirichletCharacter.unit_norm_eq_one _ hadm.1.unit
            have h2 : ‖DirichletCharacter.changeLevel hs β ((m : ZMod L) - x)‖ = 1 := by
              simpa only [hadm.2.unit_spec] using DirichletCharacter.unit_norm_eq_one _ hadm.2.unit
            rw [norm_mul, h1, h2, mul_one]
      _ = ((Finset.univ.filter (aY.vh.admissible (m : ZMod L))).card : ℝ) := by simp
  have hpos : 0 < ‖aY.vh.J (1 : DirichletCharacter ℂ L) 1 (m : ZMod L)‖ := by
    have h7 := aY.oM.H7 L m he
    have hj_pos : (0 : ℝ) < aY.oM.jN L m := by
      split_ifs at h7 <;> linarith
    unfold aY.oM.jN at hj_pos
    by_contra! hle0
    have h0 : ‖aY.vh.J (1 : DirichletCharacter ℂ L) 1 (m : ZMod L)‖ = 0 :=
      le_antisymm hle0 (norm_nonneg _)
    simp only [h0, mul_zero, zero_div, lt_self_iff_false] at hj_pos
  have hnorm_id : ‖aY.qL.series α β m‖ * ‖aY.vh.J (1 : DirichletCharacter ℂ L) 1 (m : ZMod L)‖ =
      ‖aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m‖ *
        ‖aY.vh.J (DirichletCharacter.changeLevel hr α)
          (DirichletCharacter.changeLevel hs β) (m : ZMod L)‖ := by
    have h := congrArg norm hid
    change ‖aY.qL.series α β m * aY.vh.J (1 : DirichletCharacter ℂ L) 1 (m : ZMod L)‖ =
        ‖aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m *
          aY.vh.J (DirichletCharacter.changeLevel hr α)
            (DirichletCharacter.changeLevel hs β) (m : ZMod L)‖ at h
    simpa only [norm_mul] using h
  have hmul_le : ‖aY.qL.series α β m‖ * ‖aY.vh.J (1 : DirichletCharacter ℂ L) 1 (m : ZMod L)‖ ≤
      ‖aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m‖ *
        ‖aY.vh.J (1 : DirichletCharacter ℂ L) 1 (m : ZMod L)‖ := by
    rw [hnorm_id]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hser : ‖aY.qL.series α β m‖ ≤
      ‖aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m‖ :=
    le_of_mul_le_mul_right hmul_le hpos
  exact hser.trans (aY.d5.Tv m hm)

private lemma coeff_aS3_half :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {r s : ℕ} [NeZero r] [NeZero s]
      (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s),
      α.IsPrimitive → β.IsPrimitive → ∀ m : ℕ, 0 < m → Even m →
        Summable (fun t : ℕ => (t : ℝ) ^ (1 / 2 : ℝ) * ‖aY.jZ.coefficient α β m (Nat.lcm r s * t)‖) ∧
        (∑' t : ℕ, (t : ℝ) ^ (1 / 2 : ℝ) * ‖aY.jZ.coefficient α β m (Nat.lcm r s * t)‖) ≤
          ‖aY.jZ.coefficient α β m (Nat.lcm r s)‖ * (U * (3 : ℝ) ^ m.primeFactors.card) := by
  have h : ∀ {r s : ℕ} [NeZero r] [NeZero s]
      (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s),
      α.IsPrimitive → β.IsPrimitive → ∀ m : ℕ, 0 < m → Even m → _ :=
    fun α β hα hβ m hm he => aY.agN.aS3 hα hβ m hm he (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max _ 0, le_max_right _ _, fun α β hα hβ m hm he => ⟨(h α β hα hβ m hm he).1,
    (h α β hα hβ m hm he).2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg _))⟩⟩

lemma weighted_coeff_sum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s : ℕ} [NeZero r] [NeZero s]
      (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s),
      α.IsPrimitive → β.IsPrimitive → ∀ m : ℕ, 0 < m → Even m →
        Summable (fun q : ℕ => (q : ℝ) ^ (1 / 2 : ℝ) * ‖aY.jZ.coefficient α β m q‖) ∧
        (∑' q : ℕ, (q : ℝ) ^ (1 / 2 : ℝ) * ‖aY.jZ.coefficient α β m q‖) ≤
          C * ((Nat.lcm r s : ℕ) : ℝ) ^ (1 / 2 : ℝ) * aY.d5.c8 m * (m : ℝ) ^ ε := by
  obtain ⟨U, hU, hS3⟩ := coeff_aS3_half
  obtain ⟨D, hD, hfactor⟩ := aY.agN.aXl hε
  refine ⟨4 * max U 1 * D, by positivity, ?_⟩
  intro r s _ _ α β hα hβ m hm he
  let L := Nat.lcm r s
  have hL_pos : 0 < L := Nat.lcm_pos (NeZero.pos r) (NeZero.pos s)
  have hw := hS3 α β hα hβ m hm he
  let g : ℕ → ℝ := fun q => (q : ℝ) ^ (1 / 2 : ℝ) * ‖aY.jZ.coefficient α β m q‖
  let f : ℕ → ℝ := fun t => (t : ℝ) ^ (1 / 2 : ℝ) * ‖aY.jZ.coefficient α β m (L * t)‖
  have hgf : ∀ t : ℕ, g (L * t) = (L : ℝ) ^ (1 / 2 : ℝ) * f t := by
    intro t
    dsimp [g, f]
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg L) (Nat.cast_nonneg t)]
    ring
  have hf_sum : Summable (fun t : ℕ => g (L * t)) := by
    simpa only [hgf] using hw.1.mul_left ((L : ℝ) ^ (1 / 2 : ℝ))
  have hinj : Function.Injective (fun t : ℕ => L * t) := fun a b h => Nat.eq_of_mul_eq_mul_left hL_pos h
  have hzero : ∀ q : ℕ, q ∉ Set.range (fun t : ℕ => L * t) → g q = 0 := by
    intro q hq
    have hnd : ¬ L ∣ q := fun ⟨t, ht⟩ => hq ⟨t, ht.symm⟩
    dsimp [g]
    rw [aY.zW.D9 α β m q hnd, norm_zero, mul_zero]
  have hg_sum : Summable g :=
    (Function.Injective.summable_iff hinj hzero).mp hf_sum
  have hg_tsum : (∑' q : ℕ, g q) = (L : ℝ) ^ (1 / 2 : ℝ) * ∑' t : ℕ, f t := by
    rw [← tsum_mul_left]
    simp_rw [← hgf]
    exact ((Function.Injective.hasSum_iff hinj hzero).mp hf_sum.hasSum).tsum_eq
  have hsingle : ‖aY.jZ.coefficient α β m L‖ ≤ ∑' q : ℕ, ‖aY.jZ.coefficient α β m q‖ :=
    (aY.jZ.Dj α β m hm).le_tsum L (fun _ _ => norm_nonneg _)
  have habs := aY.zW.JN hα hβ m hm he
  have hcoeff : ‖aY.jZ.coefficient α β m L‖ ≤ 4 * aY.d5.c8 m := by
    calc
      ‖aY.jZ.coefficient α β m L‖ ≤ ∑' q : ℕ, ‖aY.jZ.coefficient α β m q‖ := hsingle
      _ = ‖aY.qL.series α β m‖ * ∏' p : ℕ, aY.zW.correction (L * m) p := habs
      _ ≤ ‖aY.qL.series α β m‖ * 4 :=
            mul_le_mul_of_nonneg_left (aY.zW.Nv _) (norm_nonneg _)
      _ ≤ aY.d5.c8 m * 4 :=
            mul_le_mul_of_nonneg_right (norm_series_le_c8 hα hβ m hm he) (by norm_num)
      _ = 4 * aY.d5.c8 m := by ring
  refine ⟨hg_sum, ?_⟩
  rw [show (∑' q : ℕ, (q : ℝ) ^ (1 / 2 : ℝ) * ‖aY.jZ.coefficient α β m q‖) = ∑' q : ℕ, g q from rfl,
    hg_tsum]
  calc
    (L : ℝ) ^ (1 / 2 : ℝ) * ∑' t : ℕ, f t
        ≤ (L : ℝ) ^ (1 / 2 : ℝ) * (‖aY.jZ.coefficient α β m L‖ * (U * (3 : ℝ) ^ m.primeFactors.card)) :=
          mul_le_mul_of_nonneg_left hw.2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ (L : ℝ) ^ (1 / 2 : ℝ) * ((4 * aY.d5.c8 m) * (max U 1 * (D * (m : ℝ) ^ ε))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hcoeff ?_ (by positivity) ?_) ?_
          · exact mul_le_mul (le_max_left U 1) (hfactor m hm) (by positivity) (by positivity)
          · unfold aY.d5.c8; positivity
          · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = (4 * max U 1 * D) * (L : ℝ) ^ (1 / 2 : ℝ) * aY.d5.c8 m * (m : ℝ) ^ ε := by ring

lemma DN_gen_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s : ℕ} [NeZero r] [NeZero s]
      (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s),
      α.IsPrimitive → β.IsPrimitive →
      ∀ (M₁ M₂ : ℝ → ℂ) (I_val : ℂ) (N P m : ℕ),
        0 < P → 2 * P ≤ N → 0 < m → Even m → m ≤ N →
        ‖I_val‖ ≤ (N : ℝ) →
        (∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
          ‖(∫ t in Set.Icc (-h) h, M₁ t * M₂ t * dS (-(m : ℝ) * t)) - I_val‖ ≤ 1 / (2 * h)) →
        ‖(∑ q ∈ Finset.Icc 1 P, aY.jZ.coefficient α β m q *
            ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
              M₁ t * M₂ t * dS (-(m : ℝ) * t)) -
          aY.qL.series α β m * I_val‖ ≤
          C * ((Nat.lcm r s : ℕ) : ℝ) ^ (1 / 2 : ℝ) * aY.d5.c8 m * (m : ℝ) ^ ε * N / (P : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hweight⟩ := weighted_coeff_sum_le hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro r s _ _ α β hα hβ M₁ M₂ I_val N P m hP hPN hm he hmN hI htail_int
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hroot : 0 < (P : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hPr _
  let c : ℕ → ℂ := aY.jZ.coefficient α β m
  let W : ℝ := ∑' q : ℕ, (q : ℝ) ^ (1 / 2 : ℝ) * ‖c q‖
  obtain ⟨hws, hW⟩ := hweight α β hα hβ m hm he
  have hW0 : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  have hfinite : (∑ q ∈ Finset.Icc 1 P, (q : ℝ) ^ (1 / 2 : ℝ) * ‖c q‖) ≤ W :=
    hws.sum_le_tsum _ (fun _ _ => by positivity)
  have hpoint (q : ℕ) (hq : q ∈ Finset.Icc 1 P) :
      ‖(∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
          M₁ t * M₂ t * dS (-(m : ℝ) * t)) - I_val‖ ≤
        (N : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) / (P : ℝ) ^ (1 / 2 : ℝ) := by
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
    have hqP : (q : ℝ) ≤ P := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    have hrad : 0 < (P : ℝ) / ((q : ℝ) * N) := by positivity
    have hrad1 : (P : ℝ) / ((q : ℝ) * N) ≤ 1 / 2 := by
      apply (div_le_iff₀ (mul_pos hqpos hNr)).mpr
      have hqn : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hPNr : (2 : ℝ) * P ≤ N := by exact_mod_cast hPN
      nlinarith
    have hh := htail_int _ hrad hrad1
    have hprod : (q : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        (q : ℝ) = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hqpos]; norm_num
        _ ≤ (q : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hqpos.le hqP (by norm_num)) (by positivity)
    apply hh.trans
    have hsq : ((P : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = P := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hPr.le]; norm_num
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * ((P : ℝ) / ((q : ℝ) * N))) hroot).mpr
    field_simp
    nlinarith [mul_nonneg hNr.le (show 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) by positivity)]
  have hc0 : c 0 = 0 := by simp [c, aY.jZ.coefficient]
  have hs : Summable (fun q : ℕ => ‖c q‖) := aY.jZ.Dj α β m hm
  have htail := aY.adw.aPz hc0 hs hws hP
  have h1 :
      ‖(∑ q ∈ Finset.Icc 1 P, c q *
          ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
            M₁ t * M₂ t * dS (-(m : ℝ) * t)) - (∑ q ∈ Finset.Icc 1 P, c q) * I_val‖ ≤
        N * W / (P : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      ‖∑ q ∈ Finset.Icc 1 P, (c q *
          (∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
            M₁ t * M₂ t * dS (-(m : ℝ) * t)) - c q * I_val)‖
          ≤ ∑ q ∈ Finset.Icc 1 P, ‖c q *
              ((∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
                M₁ t * M₂ t * dS (-(m : ℝ) * t)) - I_val)‖ := by
            refine (norm_sum_le _ _).trans_eq ?_
            congr 1; ext q; rw [mul_sub]
      _ ≤ ∑ q ∈ Finset.Icc 1 P, ‖c q‖ * ((N : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) / (P : ℝ) ^ (1 / 2 : ℝ)) := by
            apply Finset.sum_le_sum
            intro q hq
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hpoint q hq) (norm_nonneg _)
      _ = (N : ℝ) * (∑ q ∈ Finset.Icc 1 P, (q : ℝ) ^ (1 / 2 : ℝ) * ‖c q‖) / (P : ℝ) ^ (1 / 2 : ℝ) := by
            simp only [Finset.mul_sum, Finset.sum_div]
            apply Finset.sum_congr rfl; intro q _; ring
      _ ≤ N * W / (P : ℝ) ^ (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfinite hNr.le) hroot.le
  have hseries : aY.qL.series α β m = ∑' q : ℕ, c q := rfl
  calc
    ‖(∑ q ∈ Finset.Icc 1 P, c q *
        ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
          M₁ t * M₂ t * dS (-(m : ℝ) * t)) - aY.qL.series α β m * I_val‖
        ≤ ‖(∑ q ∈ Finset.Icc 1 P, c q *
              ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
                M₁ t * M₂ t * dS (-(m : ℝ) * t)) - (∑ q ∈ Finset.Icc 1 P, c q) * I_val‖ +
            ‖((∑ q ∈ Finset.Icc 1 P, c q) - aY.qL.series α β m) * I_val‖ := by
          have hh := norm_add_le
            ((∑ q ∈ Finset.Icc 1 P, c q *
              ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
                M₁ t * M₂ t * dS (-(m : ℝ) * t)) - (∑ q ∈ Finset.Icc 1 P, c q) * I_val)
            (((∑ q ∈ Finset.Icc 1 P, c q) - aY.qL.series α β m) * I_val)
          convert hh using 1; congr 1; ring
    _ ≤ (N : ℝ) * W / (P : ℝ) ^ (1 / 2 : ℝ) + (W / (P : ℝ) ^ (1 / 2 : ℝ)) * N := by
          apply add_le_add h1
          rw [norm_mul, hseries]
          exact mul_le_mul htail hI (norm_nonneg _) (by positivity)
    _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ 2 * (N : ℝ) / (P : ℝ) ^ (1 / 2 : ℝ))
          convert hh using 1 <;> ring

lemma one_sub_rpow_ge {Y : ℕ} {β : ℝ} (hY : 2 ≤ Y) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (1 / 2 : ℝ) * min 1 ((1 - β) * Real.log (Y : ℝ)) ≤ 1 - (Y : ℝ) ^ (β - 1) := by
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  have hY0 : (0 : ℝ) < Y := zero_lt_one.trans hY1
  have hlog : 0 < Real.log (Y : ℝ) := Real.log_pos hY1
  let u : ℝ := (1 - β) * Real.log (Y : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hexp : (Y : ℝ) ^ (β - 1) = Real.exp (-u) := by
    rw [Real.rpow_def_of_pos hY0]
    congr 1
    dsimp [u]
    ring
  rw [hexp]
  have hadd : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h1 : u / (1 + u) ≤ 1 - Real.exp (-u) := by
    have hrec : Real.exp (-u) ≤ 1 / (1 + u) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) hadd
    have hid : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp; ring
    linarith
  by_cases hu1 : u ≤ 1
  · have hmin : min 1 u = u := min_eq_right hu1
    have h2 : (1 / 2 : ℝ) * u ≤ u / (1 + u) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    rw [hmin]
    exact h2.trans h1
  · push Not at hu1
    have hmin : min 1 u = 1 := min_eq_left hu1.le
    have h2 : (1 / 2 : ℝ) * 1 ≤ u / (1 + u) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [hmin]
    exact h2.trans h1

lemma siegel_four_term_re_ge
    (χ₁ : OAI.Ostmann.PrimitiveComplexCharacter) (hsq : χ₁.character ^ 2 = 1)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    {N m : ℕ} (hN : 1000 ≤ N) (hm_lo : N / 2 < m) (hm_hi : m ≤ N) (he : Even m) :
    (Binary13.Products.dO / 32) * kG.singular m * (N : ℝ) *
        (min 1 ((1 - β₁) * Real.log (N : ℝ))) ^ 2 ≤
      (aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m *
          (CX.l6 N (N / 10) m : ℂ) -
        aY.qL.series (1 : DirichletCharacter ℂ 1) χ₁.character m *
          I_1_beta N (N / 10) β₁ m -
        aY.qL.series χ₁.character (1 : DirichletCharacter ℂ 1) m *
          I_1_beta N (N / 10) β₁ m +
        aY.qL.series χ₁.character χ₁.character m *
          I_beta_beta N (N / 10) β₁ m).re := by
  let Y := N / 10
  let r₁ := χ₁.modulus
  letI : NeZero r₁ := ⟨χ₁.positive.ne'⟩
  have hm0 : 0 < m := by omega
  let A_m : Finset (ZMod r₁) := Finset.univ.filter (aY.vh.admissible (m : ZMod r₁))
  let P_m : Finset (ℕ × ℕ) :=
    ((Finset.Ioc Y N) ×ˢ (Finset.Ioc Y N)).filter (fun p => p.1 + p.2 = m)
  have hA_card : 0 < A_m.card := by
    have h7 := aY.oM.H7 r₁ m he
    have hj_pos : (0 : ℝ) < aY.oM.jN r₁ m := by
      split_ifs at h7 <;> linarith
    unfold aY.oM.jN at hj_pos
    rw [aY.vh.Qg (m : ZMod r₁), Complex.norm_natCast] at hj_pos
    by_contra! h0
    have hz : A_m.card = 0 := Nat.eq_zero_of_le_zero h0
    simp only [A_m, hz, Nat.cast_zero, mul_zero, zero_div, lt_self_iff_false] at hj_pos
  have hA_pos : (0 : ℝ) < A_m.card := Nat.cast_pos.mpr hA_card
  have hA_ne : (A_m.card : ℂ) ≠ 0 := by exact_mod_cast hA_card.ne'
  have hJ11 : aY.vh.J (1 : DirichletCharacter ℂ r₁) 1 (m : ZMod r₁) = (A_m.card : ℂ) :=
    aY.vh.Qg (m : ZMod r₁)
  have h1c := aY.vh.AH isPrimitive_one_level_one χ₁.primitive (one_dvd r₁) (dvd_refl r₁) m hm0
  have hc1 := aY.vh.AH χ₁.primitive isPrimitive_one_level_one (dvd_refl r₁) (one_dvd r₁) m hm0
  have hcc := aY.vh.AH χ₁.primitive χ₁.primitive (dvd_refl r₁) (dvd_refl r₁) m hm0
  simp only [DirichletCharacter.changeLevel_one, DirichletCharacter.changeLevel_self] at h1c hc1 hcc
  rw [hJ11] at h1c hc1 hcc
  let S₀ : ℂ := aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m
  have hS₀_eq : S₀ = ((2 * Binary13.Products.dO * kG.singular m : ℝ) : ℂ) :=
    aY.jR.aDs m hm0 he
  have hS₀_pos : 0 < 2 * Binary13.Products.dO * kG.singular m := by
    have := Binary13.Products.qQ
    have := kG.Qy m
    positivity
  have h1c_eq : aY.qL.series (1 : DirichletCharacter ℂ 1) χ₁.character m =
      (S₀ / (A_m.card : ℂ)) * ∑ x ∈ A_m, χ₁.character ((m : ZMod r₁) - x) := by
    have hJ : aY.vh.J (1 : DirichletCharacter ℂ r₁) χ₁.character (m : ZMod r₁) =
        ∑ x ∈ A_m, χ₁.character ((m : ZMod r₁) - x) := by
      unfold aY.vh.J A_m
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : IsUnit x
      · have h1x : (1 : DirichletCharacter ℂ r₁) x = 1 := MulChar.one_apply hx
        by_cases hmx : IsUnit ((m : ZMod r₁) - x)
        · simp [aY.vh.admissible, hx, hmx, h1x]
        · simp [aY.vh.admissible, hx, hmx, MulChar.map_nonunit _ hmx]
      · simp [aY.vh.admissible, hx, MulChar.map_nonunit _ hx]
    rw [← mul_div_right_comm, eq_div_iff hA_ne]
    calc
      aY.qL.series (1 : DirichletCharacter ℂ 1) χ₁.character m * (A_m.card : ℂ)
          = S₀ * aY.vh.J (1 : DirichletCharacter ℂ r₁) χ₁.character (m : ZMod r₁) := h1c
      _ = S₀ * ∑ x ∈ A_m, χ₁.character ((m : ZMod r₁) - x) := by rw [hJ]
  have hc1_eq : aY.qL.series χ₁.character (1 : DirichletCharacter ℂ 1) m =
      (S₀ / (A_m.card : ℂ)) * ∑ x ∈ A_m, χ₁.character x := by
    have hJ : aY.vh.J χ₁.character (1 : DirichletCharacter ℂ r₁) (m : ZMod r₁) =
        ∑ x ∈ A_m, χ₁.character x := by
      unfold aY.vh.J A_m
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hmx : IsUnit ((m : ZMod r₁) - x)
      · have h1mx : (1 : DirichletCharacter ℂ r₁) ((m : ZMod r₁) - x) = 1 := MulChar.one_apply hmx
        by_cases hx : IsUnit x
        · simp [aY.vh.admissible, hx, hmx, h1mx]
        · simp [aY.vh.admissible, hx, hmx, MulChar.map_nonunit _ hx]
      · simp [aY.vh.admissible, hmx, MulChar.map_nonunit _ hmx]
    rw [← mul_div_right_comm, eq_div_iff hA_ne]
    calc
      aY.qL.series χ₁.character (1 : DirichletCharacter ℂ 1) m * (A_m.card : ℂ)
          = S₀ * aY.vh.J χ₁.character (1 : DirichletCharacter ℂ r₁) (m : ZMod r₁) := hc1
      _ = S₀ * ∑ x ∈ A_m, χ₁.character x := by rw [hJ]
  have hcc_eq : aY.qL.series χ₁.character χ₁.character m =
      (S₀ / (A_m.card : ℂ)) * ∑ x ∈ A_m, χ₁.character x * χ₁.character ((m : ZMod r₁) - x) := by
    have hJ : aY.vh.J χ₁.character χ₁.character (m : ZMod r₁) =
        ∑ x ∈ A_m, χ₁.character x * χ₁.character ((m : ZMod r₁) - x) := by
      unfold aY.vh.J A_m
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hnot
      by_cases hx : IsUnit x
      · have hmx : ¬ IsUnit ((m : ZMod r₁) - x) :=
          fun hmx => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hmx⟩)
        rw [MulChar.map_nonunit _ hmx, mul_zero]
      · rw [MulChar.map_nonunit _ hx, zero_mul]
    rw [← mul_div_right_comm, eq_div_iff hA_ne]
    calc
      aY.qL.series χ₁.character χ₁.character m * (A_m.card : ℂ)
          = S₀ * aY.vh.J χ₁.character χ₁.character (m : ZMod r₁) := hcc
      _ = S₀ * ∑ x ∈ A_m, χ₁.character x * χ₁.character ((m : ZMod r₁) - x) := by rw [hJ]
  have hI_symm : (∑ p ∈ P_m, (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) = I_1_beta N Y β₁ m := by
    unfold I_1_beta
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hsum⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpr
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, by omega⟩
    · intro p _ q _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      obtain ⟨hpr, hsum⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpr
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, by omega⟩, rfl⟩
    · intro _ _; rfl
  have h11_eq : S₀ * (CX.l6 N Y m : ℂ) = (S₀ / (A_m.card : ℂ)) * ∑ _x ∈ A_m, (P_m.card : ℂ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, CX.l6]
    change S₀ * (P_m.card : ℂ) = (S₀ / (A_m.card : ℂ)) * ((A_m.card : ℂ) * (P_m.card : ℂ))
    field_simp [hA_ne]
  have hfactor_sum :
      (S₀ * (CX.l6 N Y m : ℂ) -
        aY.qL.series (1 : DirichletCharacter ℂ 1) χ₁.character m * I_1_beta N Y β₁ m -
        aY.qL.series χ₁.character (1 : DirichletCharacter ℂ 1) m * I_1_beta N Y β₁ m +
        aY.qL.series χ₁.character χ₁.character m * I_beta_beta N Y β₁ m) =
        (S₀ / (A_m.card : ℂ)) * ∑ x ∈ A_m, ∑ p ∈ P_m,
          ((1 : ℂ) - χ₁.character x * (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) *
            ((1 : ℂ) - χ₁.character ((m : ZMod r₁) - x) * (((p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) := by
    rw [h11_eq, h1c_eq, hc1_eq, hcc_eq]
    have hinner : ∀ x ∈ A_m,
        (∑ p ∈ P_m,
          ((1 : ℂ) - χ₁.character x * (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) *
            ((1 : ℂ) - χ₁.character ((m : ZMod r₁) - x) * (((p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))) =
          (P_m.card : ℂ) - χ₁.character ((m : ZMod r₁) - x) * I_1_beta N Y β₁ m -
            χ₁.character x * I_1_beta N Y β₁ m +
            (χ₁.character x * χ₁.character ((m : ZMod r₁) - x)) * I_beta_beta N Y β₁ m := by
      intro x _
      have hexp : ∀ p ∈ P_m,
          ((1 : ℂ) - χ₁.character x * (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) *
            ((1 : ℂ) - χ₁.character ((m : ZMod r₁) - x) * (((p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) =
            (1 : ℂ) - χ₁.character ((m : ZMod r₁) - x) * (((p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ) -
              χ₁.character x * (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ) +
              (χ₁.character x * χ₁.character ((m : ZMod r₁) - x)) *
                (((p.1 : ℝ) ^ (β₁ - 1) * (p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ) := by
        intro p _
        push_cast
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        hI_symm]
      rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [hfactor_sum, hS₀_eq]
  have hreal_coef : ((((2 * Binary13.Products.dO * kG.singular m : ℝ) : ℂ)) / (A_m.card : ℂ)) =
      (((2 * Binary13.Products.dO * kG.singular m / (A_m.card : ℝ) : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [hreal_coef, Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [Complex.re_sum]
  have hPm_card : (N : ℝ) / 4 ≤ (P_m.card : ℝ) := by
    have hlo : CX.l6 N Y m = m - (2 * Y + 1) := CX.alo N Y m hm_hi
    change P_m.card = m - (2 * Y + 1) at hlo
    have hnat : N ≤ 4 * P_m.card := by
      dsimp [Y] at hlo
      omega
    have hr : (N : ℝ) ≤ 4 * (P_m.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hY2 : 2 ≤ Y := by dsimp [Y]; omega
  have hgap : (1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log (N : ℝ)) ≤ 1 - (Y : ℝ) ^ (β₁ - 1) := by
    have hN0 : (0 : ℝ) < N := by positivity
    have hY0 : (0 : ℝ) < Y := Nat.cast_pos.mpr (by omega)
    have hlog_half : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Y : ℝ) := by
      have hdiv_ge : 10 * Y ≤ N ∧ N < 10 * (Y + 1) := ⟨Nat.mul_div_le N 10, by dsimp [Y]; omega⟩
      have hnat : N ≤ Y * Y := by nlinarith
      have hsq_le : (N : ℝ) ≤ (Y : ℝ) ^ 2 := by
        simpa [pow_two] using (show (N : ℝ) ≤ ((Y * Y : ℕ) : ℝ) by exact_mod_cast hnat)
      have hl := Real.log_le_log hN0 hsq_le
      rw [Real.log_pow, Nat.cast_ofNat] at hl
      linarith
    have hlog_le : Real.log (Y : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hY0 (by exact_mod_cast (Nat.div_le_self N 10 : Y ≤ N))
    have hmin_le : min 1 ((1 - β₁) * Real.log (N : ℝ)) ≤
        2 * min 1 ((1 - β₁) * Real.log (Y : ℝ)) := by
      by_cases h1 : (1 - β₁) * Real.log (N : ℝ) ≤ 1
      · have hle_y : (1 - β₁) * Real.log (Y : ℝ) ≤ (1 - β₁) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (by linarith)
        have h2 : min 1 ((1 - β₁) * Real.log (Y : ℝ)) = (1 - β₁) * Real.log (Y : ℝ) :=
          min_eq_right (hle_y.trans h1)
        rw [min_eq_right h1, h2]
        nlinarith [mul_le_mul_of_nonneg_left hlog_half (show 0 ≤ 1 - β₁ by linarith)]
      · push Not at h1
        rw [min_eq_left h1.le]
        by_cases h2 : 1 ≤ (1 - β₁) * Real.log (Y : ℝ)
        · rw [min_eq_left h2]; norm_num
        · push Not at h2
          rw [min_eq_right h2.le]
          nlinarith [mul_le_mul_of_nonneg_left hlog_half (show 0 ≤ 1 - β₁ by linarith)]
    have hbase := one_sub_rpow_ge hY2 hβ0 hβ1
    linarith only [hmin_le, hbase]
  have hχ_real : ∀ u : ZMod r₁, IsUnit u →
      (χ₁.character u).im = 0 ∧ |(χ₁.character u).re| ≤ 1 := by
    intro u hu
    have hsq2 : χ₁.character * χ₁.character = 1 := by rwa [← pow_two]
    have h0 := congrFun (congrArg DFunLike.coe hsq2) u
    simp only [MulChar.mul_apply, MulChar.one_apply hu] at h0
    rcases mul_self_eq_one_iff.mp h0 with heq | heq
    · rw [heq]; simp
    · rw [heq]; simp
  have hterm : ∀ x ∈ A_m, ∀ p ∈ P_m,
      (1 - (Y : ℝ) ^ (β₁ - 1)) ^ 2 ≤
        (((1 : ℂ) - χ₁.character x * (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) *
          ((1 : ℂ) - χ₁.character ((m : ZMod r₁) - x) * (((p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))).re := by
    intro x hx p hp
    have hadm := (Finset.mem_filter.mp hx).2
    obtain ⟨hx_re, hx_abs⟩ := hχ_real x hadm.1
    obtain ⟨hmx_re, hmx_abs⟩ := hχ_real ((m : ZMod r₁) - x) hadm.2
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hp1_gt : (Y : ℝ) < p.1 := by exact_mod_cast (Finset.mem_Ioc.mp hp_prod.1).1
    have hp2_gt : (Y : ℝ) < p.2 := by exact_mod_cast (Finset.mem_Ioc.mp hp_prod.2).1
    have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr (by omega)
    have hp1_rpow : (p.1 : ℝ) ^ (β₁ - 1) ≤ (Y : ℝ) ^ (β₁ - 1) :=
      Real.rpow_le_rpow_of_nonpos hYpos hp1_gt.le (by linarith)
    have hp2_rpow : (p.2 : ℝ) ^ (β₁ - 1) ≤ (Y : ℝ) ^ (β₁ - 1) :=
      Real.rpow_le_rpow_of_nonpos hYpos hp2_gt.le (by linarith)
    have hp1_nn : 0 ≤ (p.1 : ℝ) ^ (β₁ - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hp2_nn : 0 ≤ (p.2 : ℝ) ^ (β₁ - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hc1 : 1 - (Y : ℝ) ^ (β₁ - 1) ≤ 1 - (χ₁.character x).re * (p.1 : ℝ) ^ (β₁ - 1) := by
      have := mul_le_mul_of_nonneg_right (abs_le.mp hx_abs).2 hp1_nn
      linarith
    have hc2 : 1 - (Y : ℝ) ^ (β₁ - 1) ≤
        1 - (χ₁.character ((m : ZMod r₁) - x)).re * (p.2 : ℝ) ^ (β₁ - 1) := by
      have := mul_le_mul_of_nonneg_right (abs_le.mp hmx_abs).2 hp2_nn
      linarith
    have h1_nn : 0 ≤ 1 - (Y : ℝ) ^ (β₁ - 1) := by
      have hYr1 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
      have hYle1 : (Y : ℝ) ^ (β₁ - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hYr1 (show β₁ - 1 ≤ 0 by linarith)
      linarith
    have hre_id :
        (((1 : ℂ) - χ₁.character x * (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) *
          ((1 : ℂ) - χ₁.character ((m : ZMod r₁) - x) * (((p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))).re =
          (1 - (χ₁.character x).re * (p.1 : ℝ) ^ (β₁ - 1)) *
            (1 - (χ₁.character ((m : ZMod r₁) - x)).re * (p.2 : ℝ) ^ (β₁ - 1)) := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero, zero_sub,
        hx_re, hmx_re]
      ring
    rw [hre_id, pow_two]
    exact mul_le_mul hc1 hc2 h1_nn (h1_nn.trans hc1)
  have hsum_ge : (A_m.card : ℝ) * (P_m.card : ℝ) * (1 - (Y : ℝ) ^ (β₁ - 1)) ^ 2 ≤
      ∑ x ∈ A_m, ∑ p ∈ P_m,
        (((1 : ℂ) - χ₁.character x * (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) *
          ((1 : ℂ) - χ₁.character ((m : ZMod r₁) - x) * (((p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))).re := by
    calc
      (A_m.card : ℝ) * (P_m.card : ℝ) * (1 - (Y : ℝ) ^ (β₁ - 1)) ^ 2
          = ∑ _x ∈ A_m, ∑ _p ∈ P_m, (1 - (Y : ℝ) ^ (β₁ - 1)) ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      _ ≤ ∑ x ∈ A_m, ∑ p ∈ P_m,
            (((1 : ℂ) - χ₁.character x * (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) *
              ((1 : ℂ) - χ₁.character ((m : ZMod r₁) - x) * (((p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))).re := by
            apply Finset.sum_le_sum
            intro x hx
            apply Finset.sum_le_sum
            intro p hp
            exact hterm x hx p hp
  have hsq_gap : ((1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log (N : ℝ))) ^ 2 ≤
      (1 - (Y : ℝ) ^ (β₁ - 1)) ^ 2 := by
    refine pow_le_pow_left₀ ?_ hgap 2
    exact mul_nonneg (by norm_num) (le_min zero_le_one (by positivity [Real.log_natCast_nonneg N]))
  have htot : (A_m.card : ℝ) * ((N : ℝ) / 4) * ((1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log (N : ℝ))) ^ 2 ≤
      ∑ x ∈ A_m, ∑ p ∈ P_m,
        (((1 : ℂ) - χ₁.character x * (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) *
          ((1 : ℂ) - χ₁.character ((m : ZMod r₁) - x) * (((p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))).re := by
    refine le_trans ?_ hsum_ge
    exact mul_le_mul (mul_le_mul_of_nonneg_left hPm_card hA_pos.le) hsq_gap (by positivity) (by positivity)
  have hcoef_nn : 0 ≤ 2 * Binary13.Products.dO * kG.singular m / (A_m.card : ℝ) :=
    div_nonneg hS₀_pos.le hA_pos.le
  calc
    (Binary13.Products.dO / 32) * kG.singular m * (N : ℝ) * (min 1 ((1 - β₁) * Real.log (N : ℝ))) ^ 2
        = (2 * Binary13.Products.dO * kG.singular m / (A_m.card : ℝ)) *
            ((A_m.card : ℝ) * ((N : ℝ) / 4) * ((1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log (N : ℝ))) ^ 2) := by
          field_simp [hA_pos.ne']
          ring
    _ ≤ (2 * Binary13.Products.dO * kG.singular m / (A_m.card : ℝ)) *
          ∑ x ∈ A_m, ∑ p ∈ P_m,
            (((1 : ℂ) - χ₁.character x * (((p.1 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ)) *
              ((1 : ℂ) - χ₁.character ((m : ZMod r₁) - x) * (((p.2 : ℝ) ^ (β₁ - 1) : ℝ) : ℂ))).re :=
        mul_le_mul_of_nonneg_left htot hcoef_nn

/-! ### Part 3.4: High-Zero Cutoff, Deuring-Heilbronn Zeta/L Bounds, and Dichotomy -/

private lemma pcc_eq_of_heq {χ₁ χ₂ : OAI.Ostmann.PrimitiveComplexCharacter}
    (hm : χ₁.modulus = χ₂.modulus)
    (hc : HEq χ₁.character χ₂.character) : χ₁ = χ₂ := by
  cases χ₁
  cases χ₂
  dsimp only at hm hc
  subst hm
  congr 1
  exact eq_of_heq hc

lemma mem_sK_of_le (P : ℕ) (χ : OAI.Ostmann.PrimitiveComplexCharacter) (hq : χ.modulus ≤ P) :
    χ ∈ aY.jR.sK P := by
  letI : NeZero P.factorial := ⟨P.factorial_ne_zero⟩
  letI : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hd : χ.modulus ∣ P.factorial := Nat.dvd_factorial χ.positive hq
  let ψ : DirichletCharacter ℂ P.factorial := DirichletCharacter.changeLevel hd χ.character
  have hne : ψ ≠ 1 := fun h => χ.nontrivial ((DirichletCharacter.changeLevel_eq_one_iff hd).mp h)
  have hcond : ψ.conductor = χ.modulus := by
    dsimp [ψ]
    rw [DirichletCharacter.conductor_changeLevel χ.character hd, χ.primitive]
  have hmem : ψ ∈ aY.jR.Dk P := aY.jR.CZ.mpr ⟨hne, hcond ▸ hq⟩
  have hqi : aY.jR.QI ψ hne = χ := by
    have hheq_aux : ∀ {q : ℕ} (hqr : q = χ.modulus) (α : DirichletCharacter ℂ q)
        (hqd : q ∣ P.factorial),
        DirichletCharacter.changeLevel hqd α = DirichletCharacter.changeLevel hd χ.character →
          HEq α χ.character := by
      intro q hqr α hqd heq
      subst hqr
      exact heq_of_eq (DirichletCharacter.changeLevel_injective hd heq)
    have hheq : HEq (aY.jR.QI ψ hne).character χ.character :=
      hheq_aux hcond ψ.primitiveCharacter (hcond.symm ▸ hd) ψ.changeLevel_primitiveCharacter
    exact pcc_eq_of_heq hcond hheq
  rw [← hqi]
  unfold aY.jR.sK
  exact Finset.mem_image.mpr ⟨⟨ψ, hmem⟩, Finset.mem_attach _ _, rfl⟩

lemma sK_subset_of_le {P₁ P₂ : ℕ} (h : P₁ ≤ P₂) : aY.jR.sK P₁ ⊆ aY.jR.sK P₂ :=
  fun χ hχ => mem_sK_of_le P₂ χ ((aY.jR.awb hχ).trans h)

lemma o8_w_diff_le (S₁ M₁ S₂ M₂ : ℝ → ℂ) (m : ℕ) {h H : ℝ}
    (hS₁ : Continuous S₁) (hM₁ : Continuous M₁) (hS₂ : Continuous S₂) (hM₂ : Continuous M₂)
    (hh : h ≤ H) :
    ‖(∫ t in Set.Icc (-h) h, S₁ t * S₂ t * dS (-(m : ℝ) * t)) -
        (∫ t in Set.Icc (-h) h, M₁ t * M₂ t * dS (-(m : ℝ) * t))‖ ≤
      aY.jR.g5 (fun t => S₁ t - M₁ t) H * aY.jR.g5 S₂ H +
        aY.jR.g5 M₁ H * aY.jR.g5 (fun t => S₂ t - M₂ t) H := by
  let W : ℝ → ℂ := fun t => dS (-(m : ℝ) * t)
  have hW : Continuous W := by unfold W dS; fun_prop
  have hS_int : IntegrableOn (fun t => S₁ t * S₂ t * W t) (Set.Icc (-h) h) :=
    ((hS₁.mul hS₂).mul hW).continuousOn.integrableOn_Icc
  have hM_int : IntegrableOn (fun t => M₁ t * M₂ t * W t) (Set.Icc (-h) h) :=
    ((hM₁.mul hM₂).mul hW).continuousOn.integrableOn_Icc
  have h1_int : IntegrableOn (fun t => (S₁ t - M₁ t) * S₂ t * W t) (Set.Icc (-h) h) :=
    (((hS₁.sub hM₁).mul hS₂).mul hW).continuousOn.integrableOn_Icc
  have h2_int : IntegrableOn (fun t => M₁ t * (S₂ t - M₂ t) * W t) (Set.Icc (-h) h) :=
    ((hM₁.mul (hS₂.sub hM₂)).mul hW).continuousOn.integrableOn_Icc
  have heq : (fun t => S₁ t * S₂ t * W t - M₁ t * M₂ t * W t) =
      fun t => (S₁ t - M₁ t) * S₂ t * W t + M₁ t * (S₂ t - M₂ t) * W t := by
    ext t; ring
  change ‖(∫ t in Set.Icc (-h) h, S₁ t * S₂ t * W t) -
      ∫ t in Set.Icc (-h) h, M₁ t * M₂ t * W t‖ ≤ _
  rw [← integral_sub hS_int hM_int, heq, integral_add h1_int h2_int]
  have hb1 := (aY.jR.ajq (fun t => S₁ t - M₁ t) S₂ W (hS₁.sub hM₁) hS₂ hW
    (fun t => (aOg _).le) h).trans
    (mul_le_mul (aY.jR.DB (hS₁.sub hM₁) hh) (aY.jR.DB hS₂ hh) (aY.jR.oX _ _) (aY.jR.oX _ _))
  have hb2 := (aY.jR.ajq M₁ (fun t => S₂ t - M₂ t) W hM₁ (hS₂.sub hM₂) hW
    (fun t => (aOg _).le) h).trans
    (mul_le_mul (aY.jR.DB hM₁ hh) (aY.jR.DB (hS₂.sub hM₂) hh) (aY.jR.oX _ _) (aY.jR.oX _ _))
  exact (norm_add_le _ _).trans (add_le_add hb1 hb2)

lemma sum_norm_coeff_le {r s : ℕ} [NeZero r] [NeZero s]
    (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s)
    (hα : α.IsPrimitive) (hβ : β.IsPrimitive) (m : ℕ) (hm : 0 < m) (he : Even m) (Q : Finset ℕ) :
    (∑ q ∈ Q, ‖aY.jZ.coefficient α β m q‖) ≤ 4 * aY.d5.c8 m := by
  calc
    (∑ q ∈ Q, ‖aY.jZ.coefficient α β m q‖)
        ≤ ∑' q : ℕ, ‖aY.jZ.coefficient α β m q‖ :=
          (aY.jZ.Dj α β m hm).sum_le_tsum _ (fun _ _ => norm_nonneg _)
    _ = ‖aY.qL.series α β m‖ * ∏' p : ℕ, aY.zW.correction (Nat.lcm r s * m) p :=
          aY.zW.JN hα hβ m hm he
    _ ≤ ‖aY.qL.series α β m‖ * 4 := mul_le_mul_of_nonneg_left (aY.zW.Nv _) (norm_nonneg _)
    _ ≤ aY.d5.c8 m * 4 := mul_le_mul_of_nonneg_right (norm_series_le_c8 hα hβ m hm he) (by norm_num)
    _ = 4 * aY.d5.c8 m := by ring

lemma gT_w_gen_sub_le {r s : ℕ} [NeZero r] [NeZero s] (F : Finset ℕ) (N P m : ℕ)
    (hN : 0 < N) (hm : 0 < m) (he : Even m)
    (α : DirichletCharacter ℂ r) (β : DirichletCharacter ℂ s)
    (hα : α.IsPrimitive) (hβ : β.IsPrimitive)
    (M₁ M₂ : ℝ → ℂ) (hM₁ : Continuous M₁) (hM₂ : Continuous M₂) :
    ‖gT_w F N P m α β -
        ∑ q ∈ Finset.Icc 1 P, aY.jZ.coefficient α β m q *
          ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
            M₁ t * M₂ t * dS (-(m : ℝ) * t)‖ ≤
      4 * aY.d5.c8 m *
        (aY.jR.g5 (fun t => S_w_char F α t - M₁ t) ((P : ℝ) / ((Nat.lcm r s : ℝ) * N)) *
            aY.jR.g5 (S_w_char F β) ((P : ℝ) / ((Nat.lcm r s : ℝ) * N)) +
          aY.jR.g5 M₁ ((P : ℝ) / ((Nat.lcm r s : ℝ) * N)) *
            aY.jR.g5 (fun t => S_w_char F β t - M₂ t) ((P : ℝ) / ((Nat.lcm r s : ℝ) * N))) := by
  let L := Nat.lcm r s
  let Q := (Finset.Icc 1 P).filter (fun q => L ∣ q)
  have hL : 0 < L := Nat.lcm_pos (NeZero.pos r) (NeZero.pos s)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let E : ℝ :=
    aY.jR.g5 (fun t => S_w_char F α t - M₁ t) ((P : ℝ) / ((L : ℝ) * N)) *
        aY.jR.g5 (S_w_char F β) ((P : ℝ) / ((L : ℝ) * N)) +
      aY.jR.g5 M₁ ((P : ℝ) / ((L : ℝ) * N)) *
        aY.jR.g5 (fun t => S_w_char F β t - M₂ t) ((P : ℝ) / ((L : ℝ) * N))
  have hE : 0 ≤ E := by
    dsimp [E]
    exact add_nonneg (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))
      (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))
  have hsub_eq : gT_w F N P m α β -
      ∑ q ∈ Finset.Icc 1 P, aY.jZ.coefficient α β m q *
        ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
          M₁ t * M₂ t * dS (-(m : ℝ) * t) =
      ∑ q ∈ Q, aY.jZ.coefficient α β m q *
        (o8_w F α β m ((P : ℝ) / ((q : ℝ) * N)) -
          ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
            M₁ t * M₂ t * dS (-(m : ℝ) * t)) := by
    unfold gT_w
    rw [← Finset.sum_sub_distrib]
    have hmul_sub : (∑ q ∈ Finset.Icc 1 P,
        (aY.jZ.coefficient α β m q * o8_w F α β m ((P : ℝ) / ((q : ℝ) * N)) -
          aY.jZ.coefficient α β m q *
            ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
              M₁ t * M₂ t * dS (-(m : ℝ) * t))) =
        ∑ q ∈ Finset.Icc 1 P, aY.jZ.coefficient α β m q *
          (o8_w F α β m ((P : ℝ) / ((q : ℝ) * N)) -
            ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
              M₁ t * M₂ t * dS (-(m : ℝ) * t)) := by
      apply Finset.sum_congr rfl; intro q _; rw [mul_sub]
    rw [hmul_sub]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hnd : ¬ L ∣ q := fun hd => hnot (Finset.mem_filter.mpr ⟨hq, hd⟩)
    rw [aY.zW.D9 α β m q hnd, zero_mul]
  rw [hsub_eq]
  calc
    ‖∑ q ∈ Q, aY.jZ.coefficient α β m q *
        (o8_w F α β m ((P : ℝ) / ((q : ℝ) * N)) -
          ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
            M₁ t * M₂ t * dS (-(m : ℝ) * t))‖
        ≤ ∑ q ∈ Q, ‖aY.jZ.coefficient α β m q‖ * E := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
          intro q hq
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hqp : 0 < q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
          have hLq : L ≤ q := Nat.le_of_dvd hqp (Finset.mem_filter.mp hq).2
          have hh : (P : ℝ) / ((q : ℝ) * N) ≤ (P : ℝ) / ((L : ℝ) * N) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg P) (mul_pos hLr hNr)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hLq) hNr.le)
          exact o8_w_diff_le (S_w_char F α) M₁ (S_w_char F β) M₂ m
            (continuous_S_w_char F α) hM₁ (continuous_S_w_char F β) hM₂ hh
    _ = (∑ q ∈ Q, ‖aY.jZ.coefficient α β m q‖) * E := (Finset.sum_mul _ _ _).symm
    _ ≤ (4 * aY.d5.c8 m) * E :=
          mul_le_mul_of_nonneg_right (sum_norm_coeff_le α β hα hβ m hm he Q) hE

lemma g8_le_of_le {N P P' : ℝ} (hN : 0 ≤ N) (hP : 0 ≤ P) (hPP' : P ≤ P')
    (i : OAI.Ostmann.PrimitiveComplexCharacter × ℂ) :
    aY.iw.g8 N P i ≤ aY.iw.g8 N P' i := by
  unfold aY.iw.g8 aY.iw.iF aY.iw.jI
  have h1 : 0 ≤ d7.multiplicity i := by unfold d7.multiplicity; positivity
  have h2 : 0 ≤ N ^ (i.2.re - 1) := Real.rpow_nonneg hN _
  have hm : min 1 (P / ((i.1.modulus : ℝ) * (1 + |i.2.im|))) ≤
      min 1 (P' / ((i.1.modulus : ℝ) * (1 + |i.2.im|))) :=
    min_le_min_left 1 (div_le_div_of_nonneg_right hPP' (by positivity))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm h1) h2

lemma g8_high_eq {N P P' : ℝ} (hP : 0 < P) (hPP' : P ≤ P')
    (i : OAI.Ostmann.PrimitiveComplexCharacter × ℂ) (him : P' ≤ 1 + |i.2.im|) :
    aY.iw.g8 N P i = (P / P') * aY.iw.g8 N P' i := by
  have hP' : 0 < P' := hP.trans_le hPP'
  have hq1 : (1 : ℝ) ≤ i.1.modulus := by exact_mod_cast i.1.positive
  have him_pos : 0 < 1 + |i.2.im| := by positivity
  have hden_ge : P' ≤ (i.1.modulus : ℝ) * (1 + |i.2.im|) := by
    calc
      P' = 1 * P' := (one_mul _).symm
      _ ≤ (i.1.modulus : ℝ) * (1 + |i.2.im|) := mul_le_mul hq1 him (by linarith) (by linarith)
  have hle1 : P / ((i.1.modulus : ℝ) * (1 + |i.2.im|)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hPP'.trans hden_ge)
  have hle2 : P' / ((i.1.modulus : ℝ) * (1 + |i.2.im|)) ≤ 1 :=
    (div_le_one (by positivity)).mpr hden_ge
  unfold aY.iw.g8 aY.iw.iF aY.iw.jI
  rw [min_eq_right hle1, min_eq_right hle2]
  field_simp [hP'.ne']

lemma high_zeros_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N P P' : ℝ,
      1 < N → 1 ≤ P → P ≤ P' → P' ≤ N ^ (2773 / 10000 : ℝ) →
      ∀ S W : Finset (OAI.Ostmann.PrimitiveComplexCharacter × ℂ),
        (∀ i ∈ S, (i.1.modulus : ℝ) ≤ P) → (∀ i ∈ S, P' ≤ 1 + |i.2.im|) →
        (∀ i ∈ S, 1 + |i.2.im| ≤ N ^ (10 : ℝ)) →
        (∀ i ∈ S, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1) → (∀ i ∈ S, i.1.L i.2 = 0) →
        (∀ j ∈ W, (j.1.modulus : ℝ) ≤ P) → (∀ j ∈ W, 1 + |j.2.im| ≤ N ^ (10 : ℝ)) →
        (∀ j ∈ W, 1 / 2 ≤ j.2.re ∧ j.2.re ≤ 1) → (∀ j ∈ W, j.1.L j.2 = 0) →
        (∑ i ∈ S, ∑ j ∈ W, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P i * aY.iw.g8 N P j) ≤
            (P / P') * C ∧
          (∑ i ∈ S, ∑ j ∈ S, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P i * aY.iw.g8 N P j) ≤
            (P / P') ^ 2 * C ∧
          (∑ i ∈ S, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P i) ≤
            (P / P') * Real.sqrt C := by
  obtain ⟨C, hC, hahm⟩ := aY.iw.ahM
  refine ⟨C, hC, ?_⟩
  intro N P P' hN hP hPP' hP'N S W hqS him_lo himS hβS hzS hqW himW hβW hzW
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP'1 : 1 ≤ P' := hP.trans hPP'
  have hP'0 : 0 < P' := zero_lt_one.trans_le hP'1
  have hqS' : ∀ i ∈ S, (i.1.modulus : ℝ) ≤ P' := fun i hi => (hqS i hi).trans hPP'
  have hqW' : ∀ j ∈ W, (j.1.modulus : ℝ) ≤ P' := fun j hj => (hqW j hj).trans hPP'
  have hSW' := hahm N P' 1 1 hN hP'1 hP'N (by norm_num) le_rfl (by norm_num) le_rfl
    S W hqS' himS hβS hzS hqW' himW hβW hzW
  have hSS' := hahm N P' 1 1 hN hP'1 hP'N (by norm_num) le_rfl (by norm_num) le_rfl
    S S hqS' himS hβS hzS hqS' himS hβS hzS
  simp only [sub_self, mul_zero, Real.rpow_zero, mul_one] at hSW' hSS'
  have hb1 : (∑ i ∈ S, ∑ j ∈ W, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P i * aY.iw.g8 N P j) ≤
      (P / P') * C := by
    calc
      (∑ i ∈ S, ∑ j ∈ W, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P i * aY.iw.g8 N P j)
          ≤ ∑ i ∈ S, ∑ j ∈ W, aY.iw.bY i.1.modulus j.1.modulus *
              ((P / P') * aY.iw.g8 N P' i) * aY.iw.g8 N P' j := by
            apply Finset.sum_le_sum
            intro i hi
            apply Finset.sum_le_sum
            intro j _
            rw [g8_high_eq hP0 hPP' i (him_lo i hi)]
            exact mul_le_mul_of_nonneg_left (g8_le_of_le hN0.le hP0.le hPP' j)
              (mul_nonneg (aY.iw.s8 _ _) (mul_nonneg (by positivity) (aY.iw.Gp hN0.le hP'0.le _)))
      _ = (P / P') * ∑ i ∈ S, ∑ j ∈ W,
            aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P' i * aY.iw.g8 N P' j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          ring
      _ ≤ (P / P') * C := mul_le_mul_of_nonneg_left hSW' (by positivity)
  have hb2 : (∑ i ∈ S, ∑ j ∈ S, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P i * aY.iw.g8 N P j) ≤
      (P / P') ^ 2 * C := by
    have heq : (∑ i ∈ S, ∑ j ∈ S, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P i * aY.iw.g8 N P j) =
        (P / P') ^ 2 * ∑ i ∈ S, ∑ j ∈ S,
          aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P' i * aY.iw.g8 N P' j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      rw [g8_high_eq hP0 hPP' i (him_lo i hi), g8_high_eq hP0 hPP' j (him_lo j hj)]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hSS' (by positivity)
  have hb3 : (∑ i ∈ S, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P i) ≤
      (P / P') * Real.sqrt C := by
    have hsq := (aY.iw.aI7 S hN0.le hP0.le).trans hb2
    have hlhs : 0 ≤ ∑ i ∈ S, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (aY.iw.Gp hN0.le hP0.le _))
    apply (sq_le_sq₀ hlhs (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact hsq
  exact ⟨hb1, hb2, hb3⟩

lemma zeta_zeros_gap_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N P g : ℝ,
      2 ≤ N → 1 ≤ P → P ≤ N ^ (2773 / 10000 : ℝ) → 0 ≤ g → g ≤ 1 / 3 →
      ∀ Z : Finset ℂ,
        (∀ ρ ∈ Z, 1 / 2 ≤ ρ.re ∧ ρ.re ≤ 1 - g ∧ riemannZeta ρ = 0) →
        (∀ ρ ∈ Z, |ρ.im| ≤ N ^ 6 + 1) →
        (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) * N ^ (ρ.re - 1) *
            min 1 (P / (1 + |ρ.im|))) ≤
          C * ((Real.log N) ^ 14 * N ^ (-g / 7) + (Real.log N) ^ 2 * N ^ (-(1 / 20 : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := v7.axO
  refine ⟨C, hC, ?_⟩
  intro N P g hN hP hPN hg hg1 Z hZ ht
  let S : Finset Vx.V1o := (Vx.V3b (N ^ 6 + 1)).filter (fun c => c.val.1 ∈ Z)
  have hmap (c : Vx.V1o) (hc : c ∈ S) : c.val.1 ∈ Z := (Finset.mem_filter.mp hc).2
  have hstrip (ρ : ℂ) (hρ : ρ ∈ Z) : ρ ∈ Vx.V59 := by
    refine ⟨by linarith [(hZ ρ hρ).1], ?_, (hZ ρ hρ).2.2⟩
    exact lt_of_not_ge (fun hh => riemannZeta_ne_zero_of_one_le_re hh (hZ ρ hρ).2.2)
  have hcard (ρ : ℂ) (hρ : ρ ∈ Z) :
      (S.filter (fun c => c.val.1 = ρ)).card = analyticOrderNatAt riemannZeta ρ := by
    rw [← Finset.card_range (analyticOrderNatAt riemannZeta ρ)]
    apply Finset.card_bij (fun c _ => c.val.2)
    · intro c hc
      have hh := c.property.2
      rw [(Finset.mem_filter.mp hc).2] at hh
      exact Finset.mem_range.mpr hh
    · intro c hc d hd hcd
      apply Subtype.ext
      exact Prod.ext ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hd).2.symm) hcd
    · intro j hj
      let c : Vx.V1o := ⟨(ρ, j), hstrip ρ hρ, Finset.mem_range.mp hj⟩
      refine ⟨c, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨(Vx.V5l _ c).mpr (ht ρ hρ), hρ⟩
  have he (f : ℂ → ℝ) : (∑ c ∈ S, f c.val.1) =
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) * f ρ := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmap f]
    apply Finset.sum_congr rfl
    intro ρ hρ
    simp only [Finset.sum_const, nsmul_eq_mul, hcard ρ hρ]
  have hb := hbound N P g hN hP hPN hg hg1 S
    (fun c hc => ⟨(hZ c.val.1 (hmap c hc)).1, (hZ c.val.1 (hmap c hc)).2.1⟩)
    (fun c hc => (Vx.V5l _ c).mp (Finset.mem_filter.mp hc).1)
  rw [he (fun ρ => v7.jT P ρ.im * N ^ (ρ.re - 1))] at hb
  convert hb using 1
  apply Finset.sum_congr rfl
  intro ρ _
  unfold v7.jT
  ring

private lemma ko_dh_hi_bound (θ₁ C_gap c_S0 ε_target : ℝ)
    (hC_gap : 0 < C_gap) (hcS0 : 0 < c_S0) (hε : 0 < ε_target) (hθ0 : 0 < θ₁)
    (hgap : ∀ N P g : ℝ, 2 ≤ N → 1 ≤ P → P ≤ N ^ (2773 / 10000 : ℝ) → 0 ≤ g → g ≤ 1 / 3 →
      ∀ Z : Finset ℂ,
        (∀ ρ ∈ Z, 1 / 2 ≤ ρ.re ∧ ρ.re ≤ 1 - g ∧ riemannZeta ρ = 0) →
        (∀ ρ ∈ Z, |ρ.im| ≤ N ^ 6 + 1) →
        (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) * N ^ (ρ.re - 1) *
            min 1 (P / (1 + |ρ.im|))) ≤
          C_gap * ((Real.log N) ^ 14 * N ^ (-g / 7) + (Real.log N) ^ 2 * N ^ (-(1 / 20 : ℝ))))
    (N : ℕ) (hN2r : (2 : ℝ) ≤ N) (P₂ lamStar : ℝ)
    (hP2_ge1 : 1 ≤ P₂) (hP2_half : (N : ℝ) ^ (4 * θ₁) / 2 ≤ P₂)
    (hP2_4_ge1 : 1 ≤ P₂ ^ 4) (hP2_4_2773 : P₂ ^ 4 ≤ (N : ℝ) ^ (2773 / 10000 : ℝ))
    (hlams_sq_low : c_S0 ^ 2 * (N : ℝ) ^ (-(θ₁ ^ 2)) ≤ lamStar ^ 2)
    (hc1 : (N : ℝ) ^ (-(11 * θ₁ - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 14 ≤ ε_target * c_S0 ^ 2 / (64 * C_gap))
    (hc2 : (N : ℝ) ^ (-(1 / 20 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 2 ≤ ε_target * c_S0 ^ 2 / (64 * C_gap))
    (Z_hi : Finset ℂ) (hZ_hi : ∀ ρ ∈ Z_hi, ρ ∈ oc.I8 (1 / 10000) ((N : ℝ) ^ 6) ∧ P₂ ^ 4 < |ρ.im|) :
    (∑ ρ ∈ Z_hi, (analyticOrderNatAt riemannZeta ρ : ℝ) * (N : ℝ) ^ (ρ.re - 1) *
        min 1 (P₂ / (1 + |ρ.im|))) ≤ ε_target / 2 * lamStar ^ 2 := by
  have hN0 : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hP2_pos : 0 < P₂ := by linarith
  have hmin_eq : ∀ ρ ∈ Z_hi,
      min 1 (P₂ / (1 + |ρ.im|)) = P₂ ^ (-3 : ℝ) * min 1 (P₂ ^ 4 / (1 + |ρ.im|)) := by
    intro ρ hρ
    have him : P₂ ^ 4 < |ρ.im| := (hZ_hi ρ hρ).2
    have h1 : P₂ / (1 + |ρ.im|) ≤ 1 := (div_le_one (by positivity)).mpr (by
      have : P₂ ≤ P₂ ^ 4 := le_self_pow₀ hP2_ge1 (by norm_num)
      linarith)
    have h2 : P₂ ^ 4 / (1 + |ρ.im|) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [min_eq_right h1, min_eq_right h2, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hP2_pos.le, Real.rpow_natCast]
    field_simp [hP2_pos.ne']
  have hgap_hi := hgap N (P₂ ^ 4) 0 hN2r hP2_4_ge1 hP2_4_2773 le_rfl (by norm_num) Z_hi
    (fun ρ hρ => by
      have hi := oc.Ih (1 / 10000) ((N : ℝ) ^ 6) ρ (hZ_hi ρ hρ).1
      exact ⟨by linarith [hi.1], by linarith [hi.2.1], hi.2.2.2.1⟩)
    (fun ρ hρ => (oc.Ih (1 / 10000) ((N : ℝ) ^ 6) ρ (hZ_hi ρ hρ).1).2.2.1)
  simp only [neg_zero, zero_div, Real.rpow_zero, mul_one] at hgap_hi
  have hP2_3 : P₂ ^ (-3 : ℝ) ≤ 8 * (N : ℝ) ^ (-(12 * θ₁)) := by
    calc
      P₂ ^ (-3 : ℝ) ≤ ((N : ℝ) ^ (4 * θ₁) / 2) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hP2_half (by norm_num)
      _ = 8 * (N : ℝ) ^ (-(12 * θ₁)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hN0.le, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
        ring
  have hsum_hi :
      (∑ ρ ∈ Z_hi, (analyticOrderNatAt riemannZeta ρ : ℝ) * (N : ℝ) ^ (ρ.re - 1) *
          min 1 (P₂ / (1 + |ρ.im|))) ≤
        P₂ ^ (-3 : ℝ) * C_gap *
          ((Real.log (N : ℝ)) ^ 14 + (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ))) := by
    calc
      (∑ ρ ∈ Z_hi, (analyticOrderNatAt riemannZeta ρ : ℝ) * (N : ℝ) ^ (ρ.re - 1) *
          min 1 (P₂ / (1 + |ρ.im|)))
          = P₂ ^ (-3 : ℝ) *
              ∑ ρ ∈ Z_hi, (analyticOrderNatAt riemannZeta ρ : ℝ) * (N : ℝ) ^ (ρ.re - 1) *
                min 1 (P₂ ^ 4 / (1 + |ρ.im|)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro ρ hρ
              rw [hmin_eq ρ hρ]
              ring
      _ ≤ P₂ ^ (-3 : ℝ) *
            (C_gap * ((Real.log (N : ℝ)) ^ 14 + (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hgap_hi (Real.rpow_nonneg hP2_pos.le _)
      _ = _ := by ring
  have ht1 : 8 * C_gap * (N : ℝ) ^ (-(12 * θ₁)) * (Real.log (N : ℝ)) ^ 14 ≤ ε_target / 4 * lamStar ^ 2 := by
    have h12 : (N : ℝ) ^ (-(12 * θ₁)) = (N : ℝ) ^ (-(11 * θ₁ - θ₁ ^ 2)) * (N : ℝ) ^ (-(θ₁ ^ 2)) *
        (N : ℝ) ^ (-θ₁) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1; ring
    have hle1 : (N : ℝ) ^ (-θ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hstep : 8 * C_gap * (N : ℝ) ^ (-(12 * θ₁)) * (Real.log (N : ℝ)) ^ 14 ≤
        8 * C_gap * ((N : ℝ) ^ (-(11 * θ₁ - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 14) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by
      calc
        8 * C_gap * (N : ℝ) ^ (-(12 * θ₁)) * (Real.log (N : ℝ)) ^ 14
            = 8 * C_gap * ((N : ℝ) ^ (-(11 * θ₁ - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 14) *
                (N : ℝ) ^ (-(θ₁ ^ 2)) * (N : ℝ) ^ (-θ₁) := by rw [h12]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hle1
    have hc1' : 8 * C_gap * ((N : ℝ) ^ (-(11 * θ₁ - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 14) ≤
        (ε_target / 4) * c_S0 ^ 2 := by
      have hm : 8 * C_gap * ((N : ℝ) ^ (-(11 * θ₁ - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 14) ≤
          (ε_target / 8) * c_S0 ^ 2 :=
        (mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ 8 * C_gap)).trans_eq
          (by field_simp [hC_gap.ne']; try ring)
      exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg c_S0))
    calc
      8 * C_gap * (N : ℝ) ^ (-(12 * θ₁)) * (Real.log (N : ℝ)) ^ 14
          ≤ ((ε_target / 4) * c_S0 ^ 2) * (N : ℝ) ^ (-(θ₁ ^ 2)) :=
            hstep.trans (mul_le_mul_of_nonneg_right hc1' (Real.rpow_nonneg hN0.le _))
      _ = (ε_target / 4) * (c_S0 ^ 2 * (N : ℝ) ^ (-(θ₁ ^ 2))) := by ring
      _ ≤ (ε_target / 4) * lamStar ^ 2 := mul_le_mul_of_nonneg_left hlams_sq_low (by positivity)
  have ht2 : 8 * C_gap * (N : ℝ) ^ (-(12 * θ₁)) * ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ))) ≤
      ε_target / 4 * lamStar ^ 2 := by
    have h12 : (N : ℝ) ^ (-(12 * θ₁)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have h20 : (N : ℝ) ^ (-(1 / 20 : ℝ)) = (N : ℝ) ^ (-(1 / 20 - θ₁ ^ 2)) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hc2' : 8 * C_gap * ((N : ℝ) ^ (-(1 / 20 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 2) ≤
        (ε_target / 4) * c_S0 ^ 2 := by
      have hm : 8 * C_gap * ((N : ℝ) ^ (-(1 / 20 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 2) ≤
          (ε_target / 8) * c_S0 ^ 2 :=
        (mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ 8 * C_gap)).trans_eq
          (by field_simp [hC_gap.ne']; try ring)
      exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg c_S0))
    calc
      8 * C_gap * (N : ℝ) ^ (-(12 * θ₁)) * ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ)))
          ≤ 8 * C_gap * 1 * ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ))) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by positivity)) (by positivity)
      _ = (8 * C_gap * ((N : ℝ) ^ (-(1 / 20 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 2)) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by
            rw [h20]; ring
      _ ≤ ((ε_target / 4) * c_S0 ^ 2) * (N : ℝ) ^ (-(θ₁ ^ 2)) :=
            mul_le_mul_of_nonneg_right hc2' (Real.rpow_nonneg hN0.le _)
      _ = (ε_target / 4) * (c_S0 ^ 2 * (N : ℝ) ^ (-(θ₁ ^ 2))) := by ring
      _ ≤ (ε_target / 4) * lamStar ^ 2 := mul_le_mul_of_nonneg_left hlams_sq_low (by positivity)
  calc
    (∑ ρ ∈ Z_hi, (analyticOrderNatAt riemannZeta ρ : ℝ) * (N : ℝ) ^ (ρ.re - 1) *
        min 1 (P₂ / (1 + |ρ.im|)))
        ≤ 8 * C_gap * (N : ℝ) ^ (-(12 * θ₁)) * (Real.log (N : ℝ)) ^ 14 +
            8 * C_gap * (N : ℝ) ^ (-(12 * θ₁)) * ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ))) := by
          have hh := mul_le_mul_of_nonneg_right hP2_3
            (by positivity : 0 ≤ C_gap * ((Real.log (N : ℝ)) ^ 14 +
              (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ))))
          exact (hsum_hi.trans_eq (by ring)).trans (hh.trans_eq (by ring))
    _ ≤ ε_target / 4 * lamStar ^ 2 + ε_target / 4 * lamStar ^ 2 := add_le_add ht1 ht2
    _ = ε_target / 2 * lamStar ^ 2 := by ring

private lemma ko_dh_lo_bound (θ₁ c_DH c'_DH C_gap c_S0 ε_target : ℝ)
    (hcDH : 0 < c_DH) (hC_gap : 0 < C_gap) (hcS0 : 0 < c_S0) (hε : 0 < ε_target)
    (hθ0 : 0 < θ₁) (hθ24 : 24 * θ₁ ≤ c'_DH) (hθE : 20 ≤ c_DH / (168 * θ₁))
    (hDH_zeta : ∀ (r₁ : ℕ) [NeZero r₁] (χ₁ : DirichletCharacter ℂ r₁) (β₁ : ℝ) (ρ₀ : ℂ) (T : ℝ),
      χ₁.IsPrimitive → χ₁ ≠ 1 → χ₁ ^ 2 = 1 →
      β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 →
      0 < ρ₀.re → riemannZeta ρ₀ = 0 →
      0 ≤ T → |ρ₀.im| ≤ T →
        min (1 / 8 : ℝ)
          (c_DH / Goldbach.logHeight r₁ T * Real.log (c'_DH / ((1 - β₁) * Goldbach.logHeight r₁ T))) ≤ 1 - ρ₀.re)
    (hgap : ∀ N P g : ℝ, 2 ≤ N → 1 ≤ P → P ≤ N ^ (2773 / 10000 : ℝ) → 0 ≤ g → g ≤ 1 / 3 →
      ∀ Z : Finset ℂ,
        (∀ ρ ∈ Z, 1 / 2 ≤ ρ.re ∧ ρ.re ≤ 1 - g ∧ riemannZeta ρ = 0) →
        (∀ ρ ∈ Z, |ρ.im| ≤ N ^ 6 + 1) →
        (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) * N ^ (ρ.re - 1) *
            min 1 (P / (1 + |ρ.im|))) ≤
          C_gap * ((Real.log N) ^ 14 * N ^ (-g / 7) + (Real.log N) ^ 2 * N ^ (-(1 / 20 : ℝ))))
    (N : ℕ) (hN2r : (2 : ℝ) ≤ N) (χ₁ : OAI.Ostmann.PrimitiveComplexCharacter) (β₁ : ℝ)
    (hsq : χ₁.character ^ 2 = 1) (hβ_hi : β₁ < 1) (hzβ : χ₁.L (β₁ : ℂ) = 0)
    (hq_le_N : (χ₁.modulus : ℝ) ≤ (N : ℝ) ^ θ₁)
    (P₂ lamStar : ℝ) (hP2_ge1 : 1 ≤ P₂) (hP2_4_le : P₂ ^ 4 ≤ (N : ℝ) ^ (16 * θ₁))
    (hP2_2773 : P₂ ≤ (N : ℝ) ^ (2773 / 10000 : ℝ)) (hP2_4_ge1 : 1 ≤ P₂ ^ 4)
    (hlams_pos : 0 < lamStar) (hlams_lt1 : lamStar < 1)
    (hlams_eq : lamStar = (1 - β₁) * Real.log (N : ℝ))
    (hbig : lamStar < (Real.log (N : ℝ)) ^ (-20 : ℝ))
    (hlams_sq_low : c_S0 ^ 2 * (N : ℝ) ^ (-(θ₁ ^ 2)) ≤ lamStar ^ 2)
    (h6_le : (6 : ℝ) ≤ (N : ℝ) ^ (7 * θ₁)) (hlog2 : 2 ≤ Real.log (N : ℝ))
    (hc2 : (N : ℝ) ^ (-(1 / 20 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 2 ≤ ε_target * c_S0 ^ 2 / (64 * C_gap))
    (hc3 : (N : ℝ) ^ (-(1 / 56 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 14 ≤ ε_target * c_S0 ^ 2 / (8 * C_gap))
    (hc4 : C_gap * (Real.log (N : ℝ)) ^ (-346 : ℝ) ≤ ε_target / 4)
    (Z_lo : Finset ℂ) (hZ_lo : ∀ ρ ∈ Z_lo, ρ ∈ oc.I8 (1 / 10000) ((N : ℝ) ^ 6) ∧ |ρ.im| ≤ P₂ ^ 4) :
    (∑ ρ ∈ Z_lo, (analyticOrderNatAt riemannZeta ρ : ℝ) * (N : ℝ) ^ (ρ.re - 1) *
        min 1 (P₂ / (1 + |ρ.im|))) ≤ ε_target / 2 * lamStar ^ 2 := by
  letI : NeZero χ₁.modulus := ⟨χ₁.positive.ne'⟩
  have hN0 : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  let T_H : ℝ := P₂ ^ 4
  let L_H : ℝ := Goldbach.logHeight χ₁.modulus T_H
  have hT_H0 : 0 ≤ T_H := by positivity
  have hL_H1 : 1 ≤ L_H := by
    have harg4 : (4 : ℝ) ≤ 2 * (χ₁.modulus : ℝ) * (2 + |T_H|) := by
      have hm1 : (1 : ℝ) ≤ χ₁.modulus := by exact_mod_cast χ₁.positive
      nlinarith [abs_nonneg T_H]
    have hexp4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    simpa only [L_H, Goldbach.logHeight, Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (hexp4.trans harg4)
  have hL_H0 : 0 < L_H := zero_lt_one.trans_le hL_H1
  have hL_H_le : L_H ≤ 24 * θ₁ * Real.log (N : ℝ) := by
    have h2T : 2 + |T_H| ≤ 3 * (N : ℝ) ^ (16 * θ₁) := by
      rw [abs_of_nonneg hT_H0]
      have h1N : (1 : ℝ) ≤ (N : ℝ) ^ (16 * θ₁) := Real.one_le_rpow hN1 (by positivity)
      linarith [hP2_4_le]
    have harg : 2 * (χ₁.modulus : ℝ) * (2 + |T_H|) ≤ (N : ℝ) ^ (24 * θ₁) := by
      calc
        2 * (χ₁.modulus : ℝ) * (2 + |T_H|)
            ≤ 2 * (N : ℝ) ^ θ₁ * (3 * (N : ℝ) ^ (16 * θ₁)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hq_le_N (by norm_num)) h2T (by positivity) (by positivity)
        _ = 6 * ((N : ℝ) ^ θ₁ * (N : ℝ) ^ (16 * θ₁)) := by ring
        _ ≤ (N : ℝ) ^ (7 * θ₁) * (N : ℝ) ^ (17 * θ₁) := by
              rw [← Real.rpow_add hN0, show θ₁ + 16 * θ₁ = 17 * θ₁ by ring]
              exact mul_le_mul_of_nonneg_right h6_le (by positivity)
        _ = (N : ℝ) ^ (24 * θ₁) := by rw [← Real.rpow_add hN0]; congr 1; ring
    have hm_pos : (0 : ℝ) < χ₁.modulus := by exact_mod_cast χ₁.positive
    have hlog := Real.log_le_log (by positivity : 0 < 2 * (χ₁.modulus : ℝ) * (2 + |T_H|)) harg
    simpa only [L_H, T_H, Goldbach.logHeight, Real.log_rpow hN0] using hlog
  let g : ℝ := min (1 / 8 : ℝ) (c_DH / (24 * θ₁ * Real.log (N : ℝ)) * Real.log (1 / lamStar))
  have h1lam : 1 ≤ 1 / lamStar := (one_le_div hlams_pos).mpr hlams_lt1.le
  have hg0 : 0 ≤ g := le_min (by norm_num) (mul_nonneg (by positivity) (Real.log_nonneg h1lam))
  have hg1 : g ≤ 1 / 3 := (min_le_left _ _).trans (by norm_num)
  have hgap_lo := hgap N P₂ g hN2r hP2_ge1 hP2_2773 hg0 hg1 Z_lo
    (fun ρ hρ => by
      have hi := oc.Ih (1 / 10000) ((N : ℝ) ^ 6) ρ (hZ_lo ρ hρ).1
      have him := (hZ_lo ρ hρ).2
      have hdh := hDH_zeta χ₁.modulus χ₁.character β₁ ρ T_H χ₁.primitive χ₁.nontrivial
        hsq hβ_hi hzβ (by linarith [hi.1]) hi.2.2.2.1 hT_H0 him
      have hrat_le : 1 / lamStar ≤ c'_DH / ((1 - β₁) * L_H) := by
        rw [div_le_div_iff₀ hlams_pos (by positivity)]
        calc
          1 * ((1 - β₁) * L_H) ≤ (1 - β₁) * (24 * θ₁ * Real.log (N : ℝ)) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_left hL_H_le (by linarith)
          _ = (24 * θ₁) * lamStar := by rw [hlams_eq]; ring
          _ ≤ c'_DH * lamStar := mul_le_mul_of_nonneg_right hθ24 hlams_pos.le
      have hlog_le : Real.log (1 / lamStar) ≤ Real.log (c'_DH / ((1 - β₁) * L_H)) :=
        Real.log_le_log (by positivity) hrat_le
      have hcoef_le : c_DH / (24 * θ₁ * Real.log (N : ℝ)) ≤ c_DH / L_H :=
        div_le_div_of_nonneg_left hcDH.le hL_H0 hL_H_le
      have hmul_le : c_DH / (24 * θ₁ * Real.log (N : ℝ)) * Real.log (1 / lamStar) ≤
          c_DH / L_H * Real.log (c'_DH / ((1 - β₁) * L_H)) :=
        mul_le_mul hcoef_le hlog_le (Real.log_nonneg h1lam) (by positivity)
      have hg_le_dh : g ≤ 1 - ρ.re := (min_le_min_left (1 / 8 : ℝ) hmul_le).trans hdh
      exact ⟨by linarith [hi.1], by linarith, hi.2.2.2.1⟩)
    (fun ρ hρ => (oc.Ih (1 / 10000) ((N : ℝ) ^ 6) ρ (hZ_lo ρ hρ).1).2.2.1)
  have hterm1 : C_gap * (Real.log (N : ℝ)) ^ 14 * (N : ℝ) ^ (-g / 7) ≤ ε_target / 4 * lamStar ^ 2 := by
    by_cases hcase : (1 / 8 : ℝ) ≤ c_DH / (24 * θ₁ * Real.log (N : ℝ)) * Real.log (1 / lamStar)
    · have hg_eq : g = 1 / 8 := min_eq_left hcase
      have hpow56 : (N : ℝ) ^ (-g / 7) = (N : ℝ) ^ (-(1 / 56 : ℝ)) := by
        rw [hg_eq]; congr 1; ring
      have hsp : (N : ℝ) ^ (-(1 / 56 : ℝ)) = (N : ℝ) ^ (-(1 / 56 - θ₁ ^ 2)) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by
        rw [← Real.rpow_add hN0]; congr 1; ring
      have hc3' : C_gap * ((N : ℝ) ^ (-(1 / 56 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 14) ≤
          (ε_target / 8) * c_S0 ^ 2 :=
        (mul_le_mul_of_nonneg_left hc3 hC_gap.le).trans_eq (by field_simp [hC_gap.ne'])
      calc
        C_gap * (Real.log (N : ℝ)) ^ 14 * (N : ℝ) ^ (-g / 7)
            = (C_gap * ((N : ℝ) ^ (-(1 / 56 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 14)) *
                (N : ℝ) ^ (-(θ₁ ^ 2)) := by rw [hpow56, hsp]; ring
        _ ≤ ((ε_target / 8) * c_S0 ^ 2) * (N : ℝ) ^ (-(θ₁ ^ 2)) :=
              mul_le_mul_of_nonneg_right hc3' (Real.rpow_nonneg hN0.le _)
        _ ≤ (ε_target / 8) * lamStar ^ 2 := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlams_sq_low (by positivity)
        _ ≤ (ε_target / 4) * lamStar ^ 2 := by nlinarith [sq_nonneg lamStar]
    · push Not at hcase
      have hg_eq : g = c_DH / (24 * θ₁ * Real.log (N : ℝ)) * Real.log (1 / lamStar) :=
        min_eq_right hcase.le
      have hpow_g : (N : ℝ) ^ (-g / 7) = lamStar ^ (c_DH / (168 * θ₁)) := by
        have hlog_inv : Real.log (1 / lamStar) = -Real.log lamStar := by rw [one_div, Real.log_inv]
        rw [Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hlams_pos, hg_eq, hlog_inv]
        congr 1
        field_simp [hlog_pos.ne']
        ring
      have hlam_20 : lamStar ^ (c_DH / (168 * θ₁)) ≤ lamStar ^ (20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hlams_pos hlams_lt1.le hθE
      have hlam_360 : lamStar ^ (20 : ℝ) ≤ (Real.log (N : ℝ)) ^ (-360 : ℝ) * lamStar ^ 2 := by
        have heq20 : lamStar ^ (20 : ℝ) = lamStar ^ (18 : ℝ) * lamStar ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hlams_pos]; congr 1; norm_num
        have h18 : lamStar ^ (18 : ℝ) ≤ ((Real.log (N : ℝ)) ^ (-20 : ℝ)) ^ (18 : ℕ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow hlams_pos.le hbig.le (by norm_num)
        have h360 : ((Real.log (N : ℝ)) ^ (-20 : ℝ)) ^ (18 : ℕ) = (Real.log (N : ℝ)) ^ (-360 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; congr 1; norm_num
        rw [heq20]
        exact mul_le_mul_of_nonneg_right (h18.trans_eq h360) (sq_nonneg lamStar)
      have hlog_comb : (Real.log (N : ℝ)) ^ 14 * (Real.log (N : ℝ)) ^ (-360 : ℝ) =
          (Real.log (N : ℝ)) ^ (-346 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hlog_pos]; congr 1; norm_num
      calc
        C_gap * (Real.log (N : ℝ)) ^ 14 * (N : ℝ) ^ (-g / 7)
            ≤ C_gap * (Real.log (N : ℝ)) ^ 14 * ((Real.log (N : ℝ)) ^ (-360 : ℝ) * lamStar ^ 2) :=
              mul_le_mul_of_nonneg_left (hpow_g ▸ (hlam_20.trans hlam_360)) (by positivity)
        _ = (C_gap * (Real.log (N : ℝ)) ^ (-346 : ℝ)) * lamStar ^ 2 := by
              rw [show C_gap * (Real.log (N : ℝ)) ^ 14 * ((Real.log (N : ℝ)) ^ (-360 : ℝ) * lamStar ^ 2) =
                  C_gap * ((Real.log (N : ℝ)) ^ 14 * (Real.log (N : ℝ)) ^ (-360 : ℝ)) * lamStar ^ 2 by ring,
                hlog_comb]
        _ ≤ (ε_target / 4) * lamStar ^ 2 := mul_le_mul_of_nonneg_right hc4 (sq_nonneg lamStar)
  have hterm2 : C_gap * ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ))) ≤ ε_target / 4 * lamStar ^ 2 := by
    have h20 : (N : ℝ) ^ (-(1 / 20 : ℝ)) = (N : ℝ) ^ (-(1 / 20 - θ₁ ^ 2)) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hc2' : C_gap * ((N : ℝ) ^ (-(1 / 20 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 2) ≤
        (ε_target / 64) * c_S0 ^ 2 :=
      (mul_le_mul_of_nonneg_left hc2 hC_gap.le).trans_eq (by field_simp [hC_gap.ne'])
    calc
      C_gap * ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ)))
          = (C_gap * ((N : ℝ) ^ (-(1 / 20 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 2)) *
              (N : ℝ) ^ (-(θ₁ ^ 2)) := by rw [h20]; ring
      _ ≤ ((ε_target / 64) * c_S0 ^ 2) * (N : ℝ) ^ (-(θ₁ ^ 2)) :=
            mul_le_mul_of_nonneg_right hc2' (Real.rpow_nonneg hN0.le _)
      _ ≤ (ε_target / 64) * lamStar ^ 2 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlams_sq_low (by positivity)
      _ ≤ (ε_target / 4) * lamStar ^ 2 := by nlinarith [sq_nonneg lamStar]
  calc
    (∑ ρ ∈ Z_lo, (analyticOrderNatAt riemannZeta ρ : ℝ) * (N : ℝ) ^ (ρ.re - 1) *
        min 1 (P₂ / (1 + |ρ.im|)))
        ≤ C_gap * (Real.log (N : ℝ)) ^ 14 * (N : ℝ) ^ (-g / 7) +
            C_gap * ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ))) := by
          exact hgap_lo.trans_eq (by ring)
    _ ≤ ε_target / 4 * lamStar ^ 2 + ε_target / 4 * lamStar ^ 2 := add_le_add hterm1 hterm2
    _ = ε_target / 2 * lamStar ^ 2 := by ring

set_option maxHeartbeats 2000000 in
lemma ko_dh_bound (θ₁ c_DH c'_DH : ℝ)
    (hcDH : 0 < c_DH) (hcDH' : 0 < c'_DH)
    (hDH_zeta : ∀ (r₁ : ℕ) [NeZero r₁] (χ₁ : DirichletCharacter ℂ r₁) (β₁ : ℝ) (ρ₀ : ℂ) (T : ℝ),
      χ₁.IsPrimitive → χ₁ ≠ 1 → χ₁ ^ 2 = 1 →
      β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 →
      0 < ρ₀.re → riemannZeta ρ₀ = 0 →
      0 ≤ T → |ρ₀.im| ≤ T →
        min (1 / 8 : ℝ)
          (c_DH / Goldbach.logHeight r₁ T * Real.log (c'_DH / ((1 - β₁) * Goldbach.logHeight r₁ T))) ≤ 1 - ρ₀.re)
    (hθ0 : 0 < θ₁) (hθ16 : 16 * θ₁ ≤ 1 / 1000)
    (hθ24 : 24 * θ₁ ≤ c'_DH) (hθE : 20 ≤ c_DH / (168 * θ₁))
    (η₀ ε_target : ℝ) (hη0 : 1 ≤ η₀) (hε : 0 < ε_target) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ (χ₁ : OAI.Ostmann.PrimitiveComplexCharacter) (β₁ : ℝ),
        χ₁.modulus ≤ ⌊(N : ℝ) ^ θ₁⌋₊ → χ₁.character ^ 2 = 1 →
        1 - η₀ / Real.log (N : ℝ) < β₁ → β₁ < 1 → χ₁.L (β₁ : ℂ) = 0 →
        oc.ko (1 / 10000) ((N : ℝ) ^ 6) N ((N : ℝ) / ⌊(N : ℝ) ^ (4 * θ₁)⌋₊) ≤
          ε_target * (min 1 ((1 - β₁) * Real.log (N : ℝ))) ^ 2 := by
  obtain ⟨C₄₁, hC₄₁, hnc41⟩ := oc.aNC 41
  obtain ⟨C_gap, hC_gap, hgap⟩ := zeta_zeros_gap_bound
  have hθ_half : 0 < θ₁ / 2 := by linarith
  have hθ_le : θ₁ / 2 ≤ 1 / 2 := by linarith
  obtain ⟨c_S0, hcS0, hsiegel⟩ := siegel_beta_lower_eps (θ₁ / 2) hθ_half hθ_le
  have hθ2_lt : θ₁ ^ 2 < 1 / 56 := by nlinarith
  have hθ2_lt2 : θ₁ ^ 2 < 11 * θ₁ := by nlinarith
  obtain ⟨Na, hNa⟩ := Filter.eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hnc41)
  have hlim_log41 : Filter.Tendsto (fun N : ℕ => C₄₁ / Real.log (N : ℝ)) Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.1 (hlim_log41.eventually_le_const hε)
  have hlim_hi : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(11 * θ₁ - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 14)
      Filter.atTop (𝓝 0) := by
    have hpow : 0 < 11 * θ₁ - θ₁ ^ 2 := by linarith [hθ2_lt2]
    have h1 := ((isLittleO_log_rpow_rpow_atTop (14 : ℝ) hpow).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.rpow_neg hN0.le, show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_comm]
  obtain ⟨Nc, hNc⟩ := Filter.eventually_atTop.1
    (hlim_hi.eventually_le_const (by positivity : 0 < ε_target * c_S0 ^ 2 / (64 * C_gap)))
  have hlim_20 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 20 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 2)
      Filter.atTop (𝓝 0) := by
    have hpow : 0 < 1 / 20 - θ₁ ^ 2 := by nlinarith
    have h1 := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hpow).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.rpow_neg hN0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_comm]
  obtain ⟨Nd, hNd⟩ := Filter.eventually_atTop.1
    (hlim_20.eventually_le_const (by positivity : 0 < ε_target * c_S0 ^ 2 / (64 * C_gap)))
  have hlim_56 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 56 - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 14)
      Filter.atTop (𝓝 0) := by
    have hpow : 0 < 1 / 56 - θ₁ ^ 2 := by linarith [hθ2_lt]
    have h1 := ((isLittleO_log_rpow_rpow_atTop (14 : ℝ) hpow).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.rpow_neg hN0.le, show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_comm]
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.1
    (hlim_56.eventually_le_const (by positivity : 0 < ε_target * c_S0 ^ 2 / (8 * C_gap)))
  have hlim_small : Filter.Tendsto (fun N : ℕ => C_gap * (Real.log (N : ℝ)) ^ (-346 : ℝ))
      Filter.atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 346)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C_gap
    simpa only [mul_zero, Function.comp_apply] using h1
  obtain ⟨Nf, hNf⟩ := Filter.eventually_atTop.1
    (hlim_small.eventually_le_const (by positivity : 0 < ε_target / 4))
  have hlim_h24 : Filter.Tendsto (fun N : ℕ => (6 : ℝ) / (N : ℝ) ^ (7 * θ₁)) Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity : 0 < 7 * θ₁)).comp
      tendsto_natCast_atTop_atTop))
  obtain ⟨Ng, hNg⟩ := Filter.eventually_atTop.1 (hlim_h24.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  have hlim_P2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (4 * θ₁)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 4 * θ₁)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Nh, hNh⟩ := Filter.eventually_atTop.1 (hlim_P2.eventually_ge_atTop 2)
  have hlim_log2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Ni, hNi⟩ := Filter.eventually_atTop.1 (hlim_log2.eventually_ge_atTop 2)
  let N_all : ℕ := max (max 2 (max Na Nb)) (max (max Nc Nd) (max (max Ne Nf) (max Ng (max Nh Ni))))
  refine ⟨N_all, by omega, ?_⟩
  intro N hN χ₁ β₁ hq hsq hβ_lo hβ_hi hzβ
  have hN2 : 2 ≤ N := by omega
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hlog2 : 2 ≤ Real.log (N : ℝ) := hNi N (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  let P₁ := ⌊(N : ℝ) ^ θ₁⌋₊
  let P₂ := ⌊(N : ℝ) ^ (4 * θ₁)⌋₊
  have hP2_rpow : (2 : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) := hNh N (by omega)
  have hP2_lt : (N : ℝ) ^ (4 * θ₁) < (P₂ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hP2_ge1 : (1 : ℝ) ≤ P₂ := by
    have : (1 : ℝ) < P₂ + 1 := by linarith
    have : 1 ≤ P₂ := by
      by_contra! h0
      have hz : P₂ = 0 := Nat.lt_one_iff.mp h0
      rw [hz, Nat.cast_zero, zero_add] at hP2_lt
      linarith
    exact_mod_cast this
  have hP2_half : (N : ℝ) ^ (4 * θ₁) / 2 ≤ P₂ := by
    have : (N : ℝ) ^ (4 * θ₁) ≤ 2 * (P₂ : ℝ) := by linarith
    linarith
  have hP2_le : (P₂ : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) := Nat.floor_le (by positivity)
  have hP2_pos : (0 : ℝ) < P₂ := by linarith
  have hP2_4_le : (P₂ : ℝ) ^ 4 ≤ (N : ℝ) ^ (16 * θ₁) := by
    calc
      (P₂ : ℝ) ^ 4 ≤ ((N : ℝ) ^ (4 * θ₁)) ^ 4 := pow_le_pow_left₀ hP2_pos.le hP2_le 4
      _ = (N : ℝ) ^ (16 * θ₁) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; ring
  have hP2_4_2773 : (P₂ : ℝ) ^ 4 ≤ (N : ℝ) ^ (2773 / 10000 : ℝ) :=
    hP2_4_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hP2_2773 : (P₂ : ℝ) ≤ (N : ℝ) ^ (2773 / 10000 : ℝ) :=
    hP2_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hP2_4_ge1 : 1 ≤ (P₂ : ℝ) ^ 4 := one_le_pow₀ hP2_ge1
  let lamN : ℝ := (1 - β₁) * Real.log (N : ℝ)
  let lamStar : ℝ := min 1 lamN
  have hlam_pos : 0 < lamN := mul_pos (by linarith) hlog_pos
  have hlams_pos : 0 < lamStar := lt_min zero_lt_one hlam_pos
  by_cases hbig : (Real.log (N : ℝ)) ^ (-20 : ℝ) ≤ lamStar
  · have hH0 : 0 < (N : ℝ) / P₂ := by positivity
    have hHN : (N : ℝ) / P₂ ≤ N := div_le_self hN0.le hP2_ge1
    have hNP : (N : ℝ) / ((N : ℝ) / P₂) ≤ (N : ℝ) ^ (2773 / 10000 : ℝ) := by
      have heq : (N : ℝ) / ((N : ℝ) / P₂) = P₂ := by field_simp [hN0.ne', hP2_pos.ne']
      rw [heq]
      exact hP2_2773
    have hnc := hNa N (by omega) ((N : ℝ) / P₂) hH0 hHN hNP
    have hlog_bd : C₄₁ / Real.log (N : ℝ) ≤ ε_target := hNb N (by omega)
    have hpow41 : ((Real.log (N : ℝ)) ^ 41)⁻¹ = (Real.log (N : ℝ))⁻¹ * ((Real.log (N : ℝ)) ^ (-20 : ℝ)) ^ 2 := by
      rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlog_pos.le, Real.rpow_natCast]
      field_simp [hlog_pos.ne']
    calc
      oc.ko (1 / 10000) ((N : ℝ) ^ 6) N ((N : ℝ) / P₂)
          ≤ C₄₁ / (Real.log (N : ℝ)) ^ 41 := hnc
      _ = (C₄₁ / Real.log (N : ℝ)) * ((Real.log (N : ℝ)) ^ (-20 : ℝ)) ^ 2 := by
          rw [div_eq_mul_inv, hpow41]; ring
      _ ≤ ε_target * lamStar ^ 2 :=
          mul_le_mul hlog_bd (pow_le_pow_left₀ (by positivity) hbig 2) (by positivity) hε.le
  · push Not at hbig
    have hlog_inv_lt1 : (Real.log (N : ℝ)) ^ (-20 : ℝ) < 1 := by
      rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlog_pos.le, Real.rpow_natCast]
      exact inv_lt_one_of_one_lt₀ (by
        have hpow20 : (2 : ℝ) ^ 20 ≤ (Real.log (N : ℝ)) ^ 20 := pow_le_pow_left₀ (by norm_num) hlog2 20
        have hgt1 : (1 : ℝ) < (2 : ℝ) ^ 20 := by norm_num
        exact lt_of_lt_of_le hgt1 hpow20)
    have hlams_lt1 : lamStar < 1 := hbig.trans hlog_inv_lt1
    have hlams_eq : lamStar = lamN :=
      min_eq_right (le_of_not_ge (fun h => not_le_of_gt hlams_lt1 (le_min le_rfl h)))
    letI : NeZero χ₁.modulus := ⟨χ₁.positive.ne'⟩
    have hq_le_N : (χ₁.modulus : ℝ) ≤ (N : ℝ) ^ θ₁ :=
      (show (χ₁.modulus : ℝ) ≤ P₁ by exact_mod_cast hq).trans (Nat.floor_le (by positivity))
    have hsieg := hsiegel χ₁.modulus χ₁.character χ₁.primitive χ₁.nontrivial hsq β₁ hβ_hi hzβ
    have h1β_low : c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) ≤ 1 - β₁ := by
      refine le_trans ?_ hsieg
      apply mul_le_mul_of_nonneg_left _ hcS0.le
      calc
        (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) = ((N : ℝ) ^ θ₁) ^ (-(θ₁ / 2)) := by
          rw [← Real.rpow_mul hN0.le]; congr 1; ring
        _ ≤ (χ₁.modulus : ℝ) ^ (-(θ₁ / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast χ₁.positive) hq_le_N (by linarith)
    have hlams_low : c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) ≤ lamStar := by
      rw [hlams_eq]
      calc
        c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) ≤ (1 - β₁) * 1 := (mul_one (1 - β₁)).symm ▸ h1β_low
        _ ≤ (1 - β₁) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith [hlog2]) (by linarith)
    have hlams_sq_low : c_S0 ^ 2 * (N : ℝ) ^ (-(θ₁ ^ 2)) ≤ lamStar ^ 2 := by
      have hsq' := pow_le_pow_left₀ (by positivity) hlams_low 2
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(θ₁ ^ 2 / 2))), ← Real.rpow_mul hN0.le] at hsq'
      convert hsq' using 2
      ring
    let Z := oc.I8 (1 / 10000) ((N : ℝ) ^ 6)
    let Z_lo := Z.filter (fun ρ => |ρ.im| ≤ (P₂ : ℝ) ^ 4)
    let Z_hi := Z.filter (fun ρ => (P₂ : ℝ) ^ 4 < |ρ.im|)
    have hZ_split : oc.ko (1 / 10000) ((N : ℝ) ^ 6) N ((N : ℝ) / P₂) =
        (∑ ρ ∈ Z_lo, (analyticOrderNatAt riemannZeta ρ : ℝ) * (N : ℝ) ^ (ρ.re - 1) *
            min 1 (P₂ / (1 + |ρ.im|))) +
          (∑ ρ ∈ Z_hi, (analyticOrderNatAt riemannZeta ρ : ℝ) * (N : ℝ) ^ (ρ.re - 1) *
            min 1 (P₂ / (1 + |ρ.im|))) := by
      unfold oc.ko
      have harg_eq : ∀ ρ : ℂ, (N : ℝ) / ((N / P₂) * (1 + |ρ.im|)) = P₂ / (1 + |ρ.im|) := by
        intro ρ
        field_simp [hN0.ne', hP2_pos.ne']
      simp only [Z_lo, Z_hi, harg_eq, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ρ _
      by_cases h : |ρ.im| ≤ (P₂ : ℝ) ^ 4 <;> simp [h, not_le.mpr, not_lt.mpr]
    have hZ_hi_bd := ko_dh_hi_bound θ₁ C_gap c_S0 ε_target hC_gap hcS0 hε hθ0 hgap N hN2r P₂ lamStar
      hP2_ge1 hP2_half hP2_4_ge1 hP2_4_2773 hlams_sq_low (hNc N (by omega)) (hNd N (by omega))
      Z_hi (fun ρ hρ => Finset.mem_filter.mp hρ)
    have h6_le : (6 : ℝ) ≤ (N : ℝ) ^ (7 * θ₁) :=
      (div_le_one (by positivity : 0 < (N : ℝ) ^ (7 * θ₁))).mp (hNg N (by omega))
    have hZ_lo_bd := ko_dh_lo_bound θ₁ c_DH c'_DH C_gap c_S0 ε_target hcDH hC_gap hcS0 hε hθ0 hθ24 hθE
      hDH_zeta hgap N hN2r χ₁ β₁ hsq hβ_hi hzβ hq_le_N P₂ lamStar hP2_ge1 hP2_4_le hP2_2773 hP2_4_ge1
      hlams_pos hlams_lt1 hlams_eq hbig hlams_sq_low h6_le hlog2 (hNd N (by omega)) (hNe N (by omega))
      (hNf N (by omega)) Z_lo (fun ρ hρ => Finset.mem_filter.mp hρ)
    rw [hZ_split]
    linarith only [hZ_lo_bd, hZ_hi_bd]

lemma bY_le_one (r s : ℕ) : aY.iw.bY r s ≤ 1 := by
  by_cases hr : 0 < r
  · by_cases hs : 0 < s
    · have hp := aY.iw.PW (r, s) ⟨hr, hs⟩
      have hge1 : (1 : ℝ) ≤ ((aY.iw.fq (r, s)).1 * (aY.iw.fq (r, s)).2 : ℕ) := by
        exact_mod_cast Nat.mul_pos hp.1 hp.2
      exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
    · have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
      subst s
      simp only [aY.iw.bY, aY.iw.fq, Nat.zero_div, mul_zero, Nat.cast_zero]
      rw [Real.zero_rpow (by norm_num)]
      norm_num
  · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
    subst r
    simp only [aY.iw.bY, aY.iw.fq, Nat.zero_div, zero_mul, Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num)]
    norm_num

lemma sum_inv_modulus_le (P : ℝ) (hP : 1 ≤ P)
    (F : Finset OAI.Ostmann.PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, (χ.modulus : ℝ) ≤ P) :
    (∑ χ ∈ F, (1 : ℝ) / (χ.modulus : ℝ)) ≤ P := by
  calc
    (∑ χ ∈ F, (1 : ℝ) / (χ.modulus : ℝ)) ≤ ∑ _q ∈ Finset.Icc 1 ⌊P⌋₊, (1 : ℝ) :=
      aY.iw.UZ P hP F hF (fun _ => 1) (fun _ _ => zero_le_one)
    _ = (⌊P⌋₊ : ℝ) := by simp
    _ ≤ P := Nat.floor_le (by linarith)

private lemma bY_one_right (s : ℕ) (hs : 0 < s) :
    aY.iw.bY 1 s = (s : ℝ) ^ (1 / 1000000 - 1 : ℝ) := by
  unfold aY.iw.bY aY.iw.fq
  rw [Nat.gcd_one_left, Nat.div_one, Nat.div_one, one_mul]

private lemma bY_self_eq_one (r : ℕ) (hr : 0 < r) : aY.iw.bY r r = 1 := by
  unfold aY.iw.bY aY.iw.fq
  rw [Nat.gcd_self, Nat.div_self hr, mul_one, Nat.cast_one, Real.one_rpow]

private lemma oF_le_bY (m r s : ℕ) : aY.iw.oF m r s ≤ aY.iw.bY r s :=
  min_le_left _ _

private lemma g5_neg (f : ℝ → ℂ) (h : ℝ) :
    aY.jR.g5 (fun t => -f t) h = aY.jR.g5 f h := by
  unfold aY.jR.g5
  simp only [norm_neg]

private lemma g5_add_le {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ℝ) :
    aY.jR.g5 (fun t => f t + g t) h ≤ aY.jR.g5 f h + aY.jR.g5 g h := by
  have hnn : 0 ≤ aY.jR.g5 (fun t => f t + g t) h := aY.jR.oX _ _
  have hnn2 : 0 ≤ aY.jR.g5 f h + aY.jR.g5 g h := add_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _)
  apply (sq_le_sq₀ hnn hnn2).mp
  unfold aY.jR.g5
  let μ : Measure ℝ := volume.restrict (Set.Icc (-h) h)
  have hf2 : IntegrableOn (fun t => ‖f t‖ ^ 2) (Set.Icc (-h) h) :=
    (hf.norm.pow 2).continuousOn.integrableOn_Icc
  have hg2 : IntegrableOn (fun t => ‖g t‖ ^ 2) (Set.Icc (-h) h) :=
    (hg.norm.pow 2).continuousOn.integrableOn_Icc
  have hfg : IntegrableOn (fun t => ‖f t‖ * ‖g t‖) (Set.Icc (-h) h) :=
    (hf.norm.mul hg.norm).continuousOn.integrableOn_Icc
  have hfgn : IntegrableOn (fun t => ‖f t + g t‖ ^ 2) (Set.Icc (-h) h) :=
    ((hf.add hg).norm.pow 2).continuousOn.integrableOn_Icc
  have hf_lp : MemLp (fun t => ‖f t‖) 2 μ :=
    (memLp_two_iff_integrable_sq hf.norm.aestronglyMeasurable).mpr hf2
  have hg_lp : MemLp (fun t => ‖g t‖) 2 μ :=
    (memLp_two_iff_integrable_sq hg.norm.aestronglyMeasurable).mpr hg2
  have hP : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hP
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa using hf_lp) (by simpa using hg_lp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hmono : ∫ t in Set.Icc (-h) h, ‖f t + g t‖ ^ 2 ≤
      (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2) + 2 * (∫ t in Set.Icc (-h) h, ‖f t‖ * ‖g t‖) +
        ∫ t in Set.Icc (-h) h, ‖g t‖ ^ 2 := by
    have h1 : ∫ t in Set.Icc (-h) h, ‖f t + g t‖ ^ 2 ≤
        ∫ t in Set.Icc (-h) h, (‖f t‖ ^ 2 + 2 * (‖f t‖ * ‖g t‖) + ‖g t‖ ^ 2) := by
      refine setIntegral_mono_on hfgn ((hf2.add (hfg.const_mul 2)).add hg2) measurableSet_Icc ?_
      intro t _
      have hnt : ‖f t + g t‖ ≤ ‖f t‖ + ‖g t‖ := norm_add_le _ _
      have hsq : ‖f t + g t‖ ^ 2 ≤ (‖f t‖ + ‖g t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnt 2
      linarith only [hsq]
    have hsplit_int : ∫ t in Set.Icc (-h) h, (‖f t‖ ^ 2 + 2 * (‖f t‖ * ‖g t‖) + ‖g t‖ ^ 2) =
        (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2) + 2 * (∫ t in Set.Icc (-h) h, ‖f t‖ * ‖g t‖) +
          ∫ t in Set.Icc (-h) h, ‖g t‖ ^ 2 := by
      have ha1 : (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2 + 2 * (‖f t‖ * ‖g t‖) + ‖g t‖ ^ 2) =
          (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2 + 2 * (‖f t‖ * ‖g t‖)) + ∫ t in Set.Icc (-h) h, ‖g t‖ ^ 2 :=
        integral_add (hf2.add (hfg.const_mul 2)) hg2
      have ha2 : (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2 + 2 * (‖f t‖ * ‖g t‖)) =
          (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2) + ∫ t in Set.Icc (-h) h, 2 * (‖f t‖ * ‖g t‖) :=
        integral_add hf2 (hfg.const_mul 2)
      have hm2 : (∫ t in Set.Icc (-h) h, 2 * (‖f t‖ * ‖g t‖)) =
          2 * ∫ t in Set.Icc (-h) h, ‖f t‖ * ‖g t‖ :=
        integral_const_mul 2 (fun t => ‖f t‖ * ‖g t‖)
      rw [ha1, ha2, hm2]
    linarith only [h1, hsplit_int]
  have h_if : 0 ≤ ∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have h_ig : 0 ≤ ∫ t in Set.Icc (-h) h, ‖g t‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have h_sum_nn : 0 ≤ (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2) + 2 * (∫ t in Set.Icc (-h) h, ‖f t‖ * ‖g t‖) +
      ∫ t in Set.Icc (-h) h, ‖g t‖ ^ 2 := by
    have h_ifg : 0 ≤ ∫ t in Set.Icc (-h) h, ‖f t‖ * ‖g t‖ :=
      integral_nonneg (fun t => mul_nonneg (norm_nonneg (f t)) (norm_nonneg (g t)))
    linarith only [h_if, h_ig, h_ifg]
  calc
    (Real.sqrt (∫ t in Set.Icc (-h) h, ‖f t + g t‖ ^ 2)) ^ 2
        = ∫ t in Set.Icc (-h) h, ‖f t + g t‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    _ ≤ (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2) + 2 * (∫ t in Set.Icc (-h) h, ‖f t‖ * ‖g t‖) +
          ∫ t in Set.Icc (-h) h, ‖g t‖ ^ 2 := hmono
    _ ≤ (Real.sqrt (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2)) ^ 2 +
          2 * (Real.sqrt (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2) *
            Real.sqrt (∫ t in Set.Icc (-h) h, ‖g t‖ ^ 2)) +
          (Real.sqrt (∫ t in Set.Icc (-h) h, ‖g t‖ ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt h_if, Real.sq_sqrt h_ig]
        linarith only [hcs]
    _ = (Real.sqrt (∫ t in Set.Icc (-h) h, ‖f t‖ ^ 2) +
          Real.sqrt (∫ t in Set.Icc (-h) h, ‖g t‖ ^ 2)) ^ 2 := by ring

private lemma g5_sub_le {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ℝ) :
    aY.jR.g5 (fun t => f t - g t) h ≤ aY.jR.g5 f h + aY.jR.g5 g h := by
  have hn := g5_add_le hf hg.neg h
  change aY.jR.g5 (fun t => f t + -g t) h ≤ aY.jR.g5 f h + aY.jR.g5 (fun t => -g t) h at hn
  rw [g5_neg] at hn
  simpa only [sub_eq_add_neg] using hn

private lemma S_w_char_one_eq (F : Finset ℕ) (t : ℝ) :
    S_w_char F (1 : DirichletCharacter ℂ 1) t = S_w F t := by
  unfold S_w_char S_w aY.jR.s7
  apply Finset.sum_congr rfl
  intro p _
  have hu : IsUnit ((p : ZMod 1)) := by
    rw [Subsingleton.elim (p : ZMod 1) 1]
    exact isUnit_one
  rw [inv_one, MulChar.one_apply hu, mul_one]

private lemma DN_eq_gen (N Y P m : ℕ) :
    (∑ q ∈ Finset.Icc 1 P, aY.jZ.coefficient (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m q *
      ∫ t in Set.Icc (-((P : ℝ) / ((q : ℝ) * N))) ((P : ℝ) / ((q : ℝ) * N)),
        CX.jW N Y t * CX.jW N Y t * dS (-(m : ℝ) * t)) = aY.adw.DN N Y P m := by
  unfold aY.adw.DN aY.adw.xB CX.oD
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  have hh : 0 ≤ (P : ℝ) / ((q : ℝ) * N) := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  congr 1
  ext t
  rw [sq, aY.jR.OH]

private lemma sum_f7_le_P_mul {N P : ℝ} (hN : 0 ≤ N) (hP : 0 ≤ P)
    (F : Finset OAI.Ostmann.PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, (χ.modulus : ℝ) ≤ P) :
    (∑ χ ∈ F, aY.iw.f7 N P χ) ≤
      P * ∑ χ ∈ F, (χ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P χ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ hχ
  have hq0 : (0 : ℝ) < χ.modulus := Nat.cast_pos.mpr χ.positive
  have hq1 : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have hcoef : (1 : ℝ) ≤ P * (χ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) := by
    calc
      (1 : ℝ) = (χ.modulus : ℝ) * (χ.modulus : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg hq0.le, Real.rpow_one, mul_inv_cancel₀ hq0.ne']
      _ ≤ P * (χ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) :=
        mul_le_mul (hF χ hχ) (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num))
          (Real.rpow_nonneg hq0.le _) hP
  have hf_nn : 0 ≤ aY.iw.f7 N P χ := aY.iw.Nt hN hP χ
  calc
    aY.iw.f7 N P χ = 1 * aY.iw.f7 N P χ := (one_mul _).symm
    _ ≤ (P * (χ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ)) * aY.iw.f7 N P χ :=
      mul_le_mul_of_nonneg_right hcoef hf_nn
    _ = P * ((χ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P χ) := by ring

private lemma sum_primeError_le {N P : ℝ} (hN : 1 ≤ N) (hP : 1 ≤ P)
    (F : Finset OAI.Ostmann.PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, (χ.modulus : ℝ) ≤ P) :
    (∑ χ ∈ F, aY.iw.primeError N P χ) ≤ P ^ 2 * N ^ (-2499 / 5000 : ℝ) * (Real.log N) ^ 3 := by
  have heq : (∑ χ ∈ F, aY.iw.primeError N P χ) =
      (P * N ^ (-2499 / 5000 : ℝ) * (Real.log N) ^ 3) * ∑ χ ∈ F, (1 : ℝ) / (χ.modulus : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    unfold aY.iw.primeError
    ring
  rw [heq]
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  calc
    (P * N ^ (-2499 / 5000 : ℝ) * (Real.log N) ^ 3) * ∑ χ ∈ F, (1 : ℝ) / (χ.modulus : ℝ)
        ≤ (P * N ^ (-2499 / 5000 : ℝ) * (Real.log N) ^ 3) * P :=
          mul_le_mul_of_nonneg_left (sum_inv_modulus_le P hP F hF) (by positivity)
    _ = P ^ 2 * N ^ (-2499 / 5000 : ℝ) * (Real.log N) ^ 3 := by ring

private lemma sum_primeError_weighted_le {N P : ℝ} (hN : 1 ≤ N) (hP : 1 ≤ P)
    (F : Finset OAI.Ostmann.PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, (χ.modulus : ℝ) ≤ P) :
    (∑ χ ∈ F, (χ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.primeError N P χ) ≤
      P ^ 2 * N ^ (-2499 / 5000 : ℝ) * (Real.log N) ^ 3 := by
  have hle : (∑ χ ∈ F, (χ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.primeError N P χ) ≤
      ∑ χ ∈ F, aY.iw.primeError N P χ := by
    apply Finset.sum_le_sum
    intro χ _
    have hq1 : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
    have hw : (χ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
    exact mul_le_of_le_one_left (aY.iw.Yk hN (by linarith) χ) hw
  exact hle.trans (sum_primeError_le hN hP F hF)

set_option maxHeartbeats 4000000 in
private lemma major_arcs_branch_A (η₀ θ₁ c_P C_Sw C_aHv C_aAW : ℝ)
    (hη0 : 1 ≤ η₀) (hθ0 : 0 < θ₁) (hθ16 : 16 * θ₁ ≤ 1 / 1000)
    (hcP : 0 < c_P) (hθP : 24 * θ₁ * η₀ ≤ c_P)
    (hP_nr : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      Goldbach.regularizedL χ ρ = 0 → (χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
        c_P / Goldbach.logHeight q ρ.im ≤ 1 - ρ.re)
    (hC_Sw : 0 < C_Sw)
    (hSw : ∀ (χ : OAI.Ostmann.PrimitiveComplexCharacter) (N Y : ℕ) (P : ℝ),
      2 ≤ N → 1 ≤ Real.log (N : ℝ) → 4 ≤ Y → Y ≤ N → N ≤ 11 * Y →
      1 ≤ P → (χ.modulus : ℝ) ≤ P → P ≤ (N : ℝ) →
      aY.jR.g5 (S_w_char ((Finset.Ioc Y N).filter Nat.Prime) χ.character)
          (P / ((χ.modulus : ℝ) * N)) ≤
        C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P χ + aY.iw.primeError N P χ))
    (hC_aHv : 1 ≤ C_aHv)
    (haHv : ∀ N P η : ℝ, 1 < N → 1 ≤ P → P ≤ N ^ (2773 / 10000 : ℝ) → 0 ≤ η →
      ∀ S W : Finset (OAI.Ostmann.PrimitiveComplexCharacter × ℂ),
        (∀ i ∈ S, (i.1.modulus : ℝ) ≤ P) → (∀ i ∈ S, 1 + |i.2.im| ≤ N ^ (10 : ℝ)) →
        (∀ i ∈ S, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1 - η / Real.log N) → (∀ i ∈ S, i.1.L i.2 = 0) →
        (∀ j ∈ W, (j.1.modulus : ℝ) ≤ P) → (∀ j ∈ W, 1 + |j.2.im| ≤ N ^ (10 : ℝ)) →
        (∀ j ∈ W, 1 / 2 ≤ j.2.re ∧ j.2.re ≤ 1) → (∀ j ∈ W, j.1.L j.2 = 0) →
        (∑ i ∈ S, ∑ j ∈ W, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P i * aY.iw.g8 N P j) ≤
          C_aHv * Real.exp (-η / 1000))
    (hC_aAW : 0 < C_aAW)
    (haAW : ∀ N P η : ℝ, 1 < N → 1 ≤ P → P ≤ N ^ (2773 / 10000 : ℝ) → 0 ≤ η →
      ∀ S : Finset (OAI.Ostmann.PrimitiveComplexCharacter × ℂ),
        (∀ i ∈ S, (i.1.modulus : ℝ) ≤ P) → (∀ i ∈ S, 1 + |i.2.im| ≤ N ^ (10 : ℝ)) →
        (∀ i ∈ S, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1 - η / Real.log N) → (∀ i ∈ S, i.1.L i.2 = 0) →
        (∑ i ∈ S, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P i) ≤
          C_aAW * Real.exp (-η / 1000))
    (hη_mix : 16 * aY.jR.rJ * C_Sw * C_aAW * Real.exp (-η₀ / 1000) ≤ Binary13.Products.dO / 16)
    (hη_quad : 2 * aY.jR.rJ * C_Sw ^ 2 * C_aHv * Real.exp (-η₀ / 1000) ≤ Binary13.Products.dO / 16) :
    ∃ N_A : ℕ, 1000 ≤ N_A ∧ ∀ N : ℕ, N_A ≤ N →
      (¬ ∃ χ₁ ∈ aY.jR.sK ⌊(N : ℝ) ^ θ₁⌋₊, ∃ β₁ : ℝ,
          1 - η₀ / Real.log (N : ℝ) < β₁ ∧ β₁ < 1 ∧ χ₁.L (β₁ : ℂ) = 0) →
      ∀ m : ℕ, N / 2 < m → m ≤ N → Even m →
        (Binary13.Products.dO / 8) * kG.singular m * (N : ℝ) ≤
          (tB_w ((Finset.Ioc (N / 10) N).filter Nat.Prime) N ⌊(N : ℝ) ^ θ₁⌋₊ m).re := by
  let d0 : ℝ := Binary13.Products.dO
  have hd0 : 0 < d0 := Binary13.Products.qQ
  have hrJ : 0 < aY.jR.rJ := aY.jR.Wl
  obtain ⟨C_E1, hC_E1, hE1⟩ := g5_E1_w_le
  obtain ⟨C_41, hC_41, hnc41⟩ := oc.aNC 41
  obtain ⟨C_hi, hC_hi, hhi⟩ := high_zeros_bound
  have hC_hi0 : 0 < C_hi := by linarith only [hC_hi]
  obtain ⟨C_MT, hC_MT, hMT⟩ := aY.adw.aMT (by positivity : (0 : ℝ) < θ₁ / 5)
  let δ_E1 : ℝ := min (1 / 2 : ℝ) (d0 / 512)
  have hδ_E1 : 0 < δ_E1 := lt_min (by norm_num) (by positivity)
  have h_log_atTop : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N_nc, hN_nc⟩ := Filter.eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hnc41)
  obtain ⟨N_log, hN_log⟩ := Filter.eventually_atTop.1 (h_log_atTop.eventually_ge_atTop (max 2 (2 * η₀)))
  have h_P1_atTop : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ θ₁) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ0).comp tendsto_natCast_atTop_atTop
  obtain ⟨N_P1, hN_P1⟩ := Filter.eventually_atTop.1 (h_P1_atTop.eventually_ge_atTop 2)
  have h_6_19 : Filter.Tendsto (fun N : ℕ => (6 : ℝ) / (N : ℝ) ^ (19 * θ₁)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N_6, hN_6⟩ := Filter.eventually_atTop.1 (h_6_19.eventually_le_const zero_lt_one)
  have h_41 : Filter.Tendsto (fun N : ℕ => C_E1 * (C_41 / (Real.log (N : ℝ)) ^ 41)) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 41) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 41 ≠ 0)).comp h_log_atTop
    simpa only [mul_zero] using (tendsto_const_nhds.div_atTop hpow).const_mul C_E1
  obtain ⟨N_41, hN_41⟩ := Filter.eventually_atTop.1 (h_41.eventually_le_const (by positivity : 0 < δ_E1 / 2))
  have h_Nerr : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2499 / 5000 - 3 * θ₁)) * (Real.log (N : ℝ)) ^ 3)
      Filter.atTop (𝓝 0) := by
    have hpow : 0 < 2499 / 5000 - 3 * θ₁ := by linarith
    have h1 := ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) hpow).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.rpow_neg hN0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_comm]
  let ε_err : ℝ := min (δ_E1 / (2 * C_E1))
    (min (d0 / (512 * aY.jR.rJ * C_Sw)) (min (d0 / (512 * aY.jR.rJ * C_Sw ^ 2 * (C_aAW + 2))) 1))
  have hε_err : 0 < ε_err := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) zero_lt_one))
  obtain ⟨N_err, hN_err⟩ := Filter.eventually_atTop.1 (h_Nerr.eventually_le_const hε_err)
  have h_3th : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(3 * θ₁))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 3 * θ₁)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let ε_3th : ℝ := min (1 / (64 * Real.sqrt C_hi))
    (min (d0 / (512 * (8 * aY.jR.rJ * C_Sw * Real.sqrt C_hi + 32 * aY.jR.rJ * C_Sw ^ 2 * C_hi))) 1)
  have hε_3th : 0 < ε_3th := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  obtain ⟨N_3th, hN_3th⟩ := Filter.eventually_atTop.1 (h_3th.eventually_le_const hε_3th)
  have h_310 : Filter.Tendsto (fun N : ℕ => 2 * C_MT * Real.sqrt 2 * (N : ℝ) ^ (-(3 * θ₁ / 10)))
      Filter.atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by positivity : 0 < 3 * θ₁ / 10)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 * C_MT * Real.sqrt 2)
    rw [mul_zero] at h1
    exact h1
  obtain ⟨N_310, hN_310⟩ := Filter.eventually_atTop.1 (h_310.eventually_le_const (by positivity : 0 < d0 / 16))
  have h_dec : Filter.Tendsto (fun N : ℕ => 30 * (N : ℝ) ^ (2 * θ₁ - 1)) Filter.atTop (𝓝 0) := by
    have hpow : 0 < 1 - 2 * θ₁ := by linarith
    have h1 := ((tendsto_rpow_neg_atTop hpow).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 30
    simpa only [mul_zero, Function.comp_apply, neg_sub] using h1
  obtain ⟨N_dec, hN_dec⟩ := Filter.eventually_atTop.1 (h_dec.eventually_le_const zero_lt_one)
  let N_A : ℕ := max (max (max 1000 N_nc) (max N_log N_P1))
    (max (max N_6 N_41) (max (max N_err N_3th) (max N_310 N_dec)))
  refine ⟨N_A, by omega, ?_⟩
  intro N hN hno m hm_lo hm_hi he
  have hN1000 : 1000 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hm0 : 0 < m := by omega
  have hlog2 : max 2 (2 * η₀) ≤ Real.log (N : ℝ) := hN_log N (by omega)
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by linarith [le_max_left (2 : ℝ) (2 * η₀)]
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  let Y := N / 10
  let F := (Finset.Ioc Y N).filter Nat.Prime
  let P₁ := ⌊(N : ℝ) ^ θ₁⌋₊
  have hP1_rpow : (2 : ℝ) ≤ (N : ℝ) ^ θ₁ := hN_P1 N (by omega)
  have hP1_lt : (N : ℝ) ^ θ₁ < (P₁ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hP1_ge1_nat : 1 ≤ P₁ := by
    by_contra! h0
    have hz : P₁ = 0 := Nat.lt_one_iff.mp h0
    rw [hz, Nat.cast_zero, zero_add] at hP1_lt
    linarith
  have hP1_ge1 : (1 : ℝ) ≤ P₁ := by exact_mod_cast hP1_ge1_nat
  have hP1_pos : (0 : ℝ) < P₁ := by positivity
  have hP1_le : (P₁ : ℝ) ≤ (N : ℝ) ^ θ₁ := Nat.floor_le (by positivity)
  have hP1_half : (N : ℝ) ^ θ₁ / 2 ≤ P₁ := by linarith
  have hP1_2773 : (P₁ : ℝ) ≤ (N : ℝ) ^ (2773 / 10000 : ℝ) :=
    hP1_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hP1_4_le : (P₁ : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 * θ₁) := by
    calc
      (P₁ : ℝ) ^ 4 ≤ ((N : ℝ) ^ θ₁) ^ 4 := pow_le_pow_left₀ hP1_pos.le hP1_le 4
      _ = (N : ℝ) ^ (4 * θ₁) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; ring
  have hP1_4_ge1 : 1 ≤ (P₁ : ℝ) ^ 4 := one_le_pow₀ hP1_ge1
  have hP1_4_2773 : (P₁ : ℝ) ^ 4 ≤ (N : ℝ) ^ (2773 / 10000 : ℝ) :=
    hP1_4_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hP1_lt_Y : 2 * P₁ * P₁ < Y := by
    have hd : 30 * (N : ℝ) ^ (2 * θ₁ - 1) ≤ 1 := hN_dec N (by omega)
    have hp2r : (2 : ℝ) * (P₁ : ℝ) * (P₁ : ℝ) ≤ 2 * (N : ℝ) ^ (2 * θ₁) := by
      have hsq : (P₁ : ℝ) ^ 2 ≤ ((N : ℝ) ^ θ₁) ^ 2 := pow_le_pow_left₀ hP1_pos.le hP1_le 2
      have h2θ : ((N : ℝ) ^ θ₁) ^ 2 = (N : ℝ) ^ (2 * θ₁) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; ring
      nlinarith [hsq, h2θ]
    have hmul : 30 * ((P₁ : ℝ) * (P₁ : ℝ)) ≤ (N : ℝ) := by
      calc
        30 * ((P₁ : ℝ) * (P₁ : ℝ)) ≤ 30 * (N : ℝ) ^ (2 * θ₁) := by linarith only [hp2r]
        _ = (30 * (N : ℝ) ^ (2 * θ₁ - 1)) * (N : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add_one hN0.ne']; congr 2; ring
        _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hd hN0.le
        _ = N := one_mul _
    have hnat : 30 * (P₁ * P₁) ≤ N := by exact_mod_cast hmul
    have h1P : 1 ≤ P₁ * P₁ := Nat.mul_pos hP1_ge1_nat hP1_ge1_nat
    dsimp [Y]
    rw [mul_assoc 2 P₁ P₁]
    omega
  have hbudget : 2 * P₁ * P₁ < N := lt_of_lt_of_le hP1_lt_Y (Nat.div_le_self N 10)
  have hPN : P₁ ≤ N := by nlinarith [hP1_ge1_nat]
  have hF_prim : ∀ p ∈ F, p.Prime ∧ P₁ < p := by
    intro p hp
    have hmp := Finset.mem_filter.mp hp
    have hpY : Y < p := (Finset.mem_Ioc.mp hmp.1).1
    exact ⟨hmp.2, by nlinarith [hP1_ge1_nat]⟩
  have hY4 : 4 ≤ Y := by dsimp [Y]; omega
  have hYN : Y ≤ N := Nat.div_le_self N 10
  have hKY : N ≤ 11 * Y := by dsimp [Y]; omega
  have hP1_leN : (P₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hPN
  have hdecomp := tB_w_eq_decomp F N P₁ m hPN hbudget hF_prim
  -- Step A1: Principal term (1, 1)
  have hP1N_le : (P₁ : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN0 (by norm_num)]
    exact_mod_cast (by nlinarith [hP1_ge1_nat] : P₁ * 2 ≤ 1 * N)
  have hjW_bd : aY.jR.g5 (CX.jW N Y) ((P₁ : ℝ) / (N : ℝ)) ≤ Real.sqrt (N : ℝ) :=
    g5_jW_le N Y hP1N_le
  have hE1_nc := hN_nc N (by omega) ((N : ℝ) / (P₁ : ℝ)) (by positivity)
    (div_le_self hN0.le hP1_ge1)
    (by
      have heq : (N : ℝ) / ((N : ℝ) / P₁) = P₁ := by field_simp [hN0.ne', hP1_pos.ne']
      rw [heq]; exact hP1_2773)
  have hNerr_bd := hN_err N (by omega)
  have herr1_bd : (P₁ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
      (N : ℝ) ^ (-(2499 / 5000 - 3 * θ₁)) * (Real.log (N : ℝ)) ^ 3 := by
    have hpow : (N : ℝ) ^ θ₁ * (N : ℝ) ^ (-2499 / 5000 : ℝ) = (N : ℝ) ^ (-(2499 / 5000 - θ₁)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hmono : (N : ℝ) ^ (-(2499 / 5000 - θ₁)) ≤ (N : ℝ) ^ (-(2499 / 5000 - 3 * θ₁)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc
      (P₁ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3
          ≤ (N : ℝ) ^ θ₁ * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
            gcongr
      _ = (N : ℝ) ^ (-(2499 / 5000 - θ₁)) * (Real.log (N : ℝ)) ^ 3 := by rw [hpow]
      _ ≤ (N : ℝ) ^ (-(2499 / 5000 - 3 * θ₁)) * (Real.log (N : ℝ)) ^ 3 := by gcongr
  have hE1_g5 : aY.jR.g5 (E1_w N Y) ((P₁ : ℝ) / (N : ℝ)) ≤ δ_E1 * Real.sqrt (N : ℝ) := by
    have hb0 := hE1 N Y (P₁ : ℝ) hN2 hlog_ge1 hY4 hYN hKY hP1_ge1 hP1_leN
    have hko_eq : (N : ℝ) / P₁ = (N : ℝ) / (P₁ : ℝ) := rfl
    have hc41' := hN_41 N (by omega)
    have herr' : C_E1 * ((P₁ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) ≤ δ_E1 / 2 := by
      calc
        C_E1 * ((P₁ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3)
            ≤ C_E1 * ε_err := mul_le_mul_of_nonneg_left (herr1_bd.trans hNerr_bd) hC_E1.le
        _ ≤ C_E1 * (δ_E1 / (2 * C_E1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hC_E1.le
        _ = δ_E1 / 2 := by field_simp [hC_E1.ne']
    calc
      aY.jR.g5 (E1_w N Y) ((P₁ : ℝ) / (N : ℝ))
          ≤ C_E1 * Real.sqrt (N : ℝ) *
              (oc.ko (1 / 10000) ((N : ℝ) ^ 6) N ((N : ℝ) / P₁) +
                (P₁ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) := hb0
      _ = Real.sqrt (N : ℝ) * (C_E1 * oc.ko (1 / 10000) ((N : ℝ) ^ 6) N ((N : ℝ) / P₁) +
              C_E1 * ((P₁ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3)) := by ring
      _ ≤ Real.sqrt (N : ℝ) * (δ_E1 / 2 + δ_E1 / 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ herr') (Real.sqrt_nonneg _)
            exact (mul_le_mul_of_nonneg_left hE1_nc hC_E1.le).trans hc41'
      _ = δ_E1 * Real.sqrt (N : ℝ) := by ring
  have hSw1_eq : (fun t => S_w_char F (1 : DirichletCharacter ℂ 1) t - CX.jW N Y t) = E1_w N Y := by
    ext t; simp [S_w_char_one_eq, E1_w, F]
  have hSw1_bd : aY.jR.g5 (S_w_char F (1 : DirichletCharacter ℂ 1)) ((P₁ : ℝ) / (N : ℝ)) ≤
      2 * Real.sqrt (N : ℝ) := by
    have hsum_eq : S_w_char F (1 : DirichletCharacter ℂ 1) = fun t => E1_w N Y t + CX.jW N Y t := by
      ext t; simp [S_w_char_one_eq, E1_w, F]
    rw [hsum_eq]
    calc
      aY.jR.g5 (fun t => E1_w N Y t + CX.jW N Y t) ((P₁ : ℝ) / (N : ℝ))
          ≤ aY.jR.g5 (E1_w N Y) ((P₁ : ℝ) / (N : ℝ)) + aY.jR.g5 (CX.jW N Y) ((P₁ : ℝ) / (N : ℝ)) :=
            g5_add_le (continuous_E1_w N Y) (CX.NV N Y) _
      _ ≤ δ_E1 * Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ) := add_le_add hE1_g5 hjW_bd
      _ ≤ 2 * Real.sqrt (N : ℝ) := by
            have hδ1 : δ_E1 ≤ 1 := (min_le_left _ _).trans (by norm_num)
            nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hc8_bd : aY.d5.c8 m ≤ 2 * kG.singular m := c8_le_two_singular hm0 he
  have hsing_pos : 0 < kG.singular m := kG.Qy m
  have h11_sub1 : ‖gT_w F N P₁ m (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) -
      aY.adw.DN N Y P₁ m‖ ≤ (d0 / 16) * kG.singular m * (N : ℝ) := by
    have hgen := gT_w_gen_sub_le F N P₁ m (by omega) hm0 he
      (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
      isPrimitive_one_level_one isPrimitive_one_level_one (CX.jW N Y) (CX.jW N Y) (CX.NV N Y) (CX.NV N Y)
    simp only [Nat.lcm_self, Nat.cast_one, one_mul, hSw1_eq, DN_eq_gen] at hgen
    calc
      ‖gT_w F N P₁ m (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) - aY.adw.DN N Y P₁ m‖
          ≤ 4 * aY.d5.c8 m * (aY.jR.g5 (E1_w N Y) ((P₁ : ℝ) / (N : ℝ)) *
              aY.jR.g5 (S_w_char F (1 : DirichletCharacter ℂ 1)) ((P₁ : ℝ) / (N : ℝ)) +
              aY.jR.g5 (CX.jW N Y) ((P₁ : ℝ) / (N : ℝ)) * aY.jR.g5 (E1_w N Y) ((P₁ : ℝ) / (N : ℝ))) := hgen
      _ ≤ 4 * (2 * kG.singular m) * ((δ_E1 * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) +
            Real.sqrt (N : ℝ) * (δ_E1 * Real.sqrt (N : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd (by norm_num)) ?_
              (add_nonneg (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))
                (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))) (by positivity)
            exact add_le_add (mul_le_mul hE1_g5 hSw1_bd (aY.jR.oX _ _) (by positivity))
              (mul_le_mul hjW_bd hE1_g5 (aY.jR.oX _ _) (by positivity))
      _ = 24 * δ_E1 * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = 24 * δ_E1 * kG.singular m * (N : ℝ) := by rw [Real.mul_self_sqrt hN0.le]
      _ ≤ (d0 / 16) * kG.singular m * (N : ℝ) := by
            have h24 : 24 * δ_E1 ≤ d0 / 16 := by
              have hle : δ_E1 ≤ d0 / 512 := min_le_right _ _
              linarith only [hle, hd0]
            have h0 : 0 ≤ kG.singular m * (N : ℝ) := by positivity
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h24 h0
  have h11_sub2 : ‖aY.adw.DN N Y P₁ m -
      aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m * (CX.l6 N Y m : ℂ)‖ ≤
      (d0 / 16) * kG.singular m * (N : ℝ) := by
    have hmt := hMT N Y P₁ m hP1_ge1_nat (by nlinarith [hP1_ge1_nat]) hm0 he hm_hi
    have hm_pow : (m : ℝ) ^ (θ₁ / 5) ≤ (N : ℝ) ^ (θ₁ / 5) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm_hi) (by positivity)
    have hroot_low' : (N : ℝ) ^ (θ₁ / 2) / Real.sqrt 2 ≤ (P₁ : ℝ) ^ (1 / 2 : ℝ) := by
      have hh : (N : ℝ) ^ (θ₁ / 2) = ((N : ℝ) ^ θ₁) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hN0.le]; congr 1; ring
      have hs : ((N : ℝ) ^ θ₁ / 2) ^ (1 / 2 : ℝ) ≤ (P₁ : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hP1_half (by norm_num)
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), ← hh, Real.inv_rpow (by norm_num),
        ← Real.sqrt_eq_rpow 2, ← div_eq_mul_inv] at hs
      exact hs
    have h310 := hN_310 N (by omega)
    have hpow : (N : ℝ) ^ (θ₁ / 5) / (N : ℝ) ^ (θ₁ / 2) = (N : ℝ) ^ (-(3 * θ₁ / 10)) := by
      rw [← Real.rpow_sub hN0]; congr 1; ring
    calc
      ‖aY.adw.DN N Y P₁ m -
          aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m * (CX.l6 N Y m : ℂ)‖
          ≤ C_MT * aY.d5.c8 m * (m : ℝ) ^ (θ₁ / 5) * (N : ℝ) / (P₁ : ℝ) ^ (1 / 2 : ℝ) := hmt
      _ ≤ C_MT * (2 * kG.singular m) * (N : ℝ) ^ (θ₁ / 5) * (N : ℝ) /
            ((N : ℝ) ^ (θ₁ / 2) / Real.sqrt 2) := by
            apply div_le_div₀ (by positivity) _ (by positivity) hroot_low'
            refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hm_pow (by positivity) (by positivity)) hN0.le
            exact mul_le_mul_of_nonneg_left hc8_bd hC_MT.le
      _ = 2 * C_MT * Real.sqrt 2 * ((N : ℝ) ^ (θ₁ / 5) / (N : ℝ) ^ (θ₁ / 2)) * kG.singular m * (N : ℝ) := by
            rw [div_div_eq_mul_div]; ring
      _ = (2 * C_MT * Real.sqrt 2 * (N : ℝ) ^ (-(3 * θ₁ / 10))) * kG.singular m * (N : ℝ) := by rw [hpow]
      _ ≤ (d0 / 16) * kG.singular m * (N : ℝ) := by gcongr
  have h11_main : (d0 / 2) * kG.singular m * (N : ℝ) ≤
      (aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m * (CX.l6 N Y m : ℂ)).re := by
    rw [aY.jR.aDs m hm0 he, CX.alo N Y m hm_hi]
    have hre : (((2 * d0 * kG.singular m : ℝ) : ℂ) * ((m - (2 * Y + 1) : ℕ) : ℂ)).re =
        2 * d0 * kG.singular m * ((m - (2 * Y + 1) : ℕ) : ℝ) := by
      simp [Complex.mul_re]
    rw [hre]
    have hnat : N ≤ 4 * (m - (2 * Y + 1)) := by dsimp [Y] at *; omega
    have hr : (N : ℝ) ≤ 4 * ((m - (2 * Y + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hds : 0 ≤ d0 * kG.singular m := by positivity
    nlinarith only [hr, hds]
  have h11_re : (3 * d0 / 8) * kG.singular m * (N : ℝ) ≤
      (gT_w F N P₁ m (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)).re := by
    let c1 : DirichletCharacter ℂ 1 := 1
    have hsub_eq : gT_w F N P₁ m c1 c1 - aY.qL.series c1 c1 m * (CX.l6 N Y m : ℂ) =
        (gT_w F N P₁ m c1 c1 - aY.adw.DN N Y P₁ m) +
          (aY.adw.DN N Y P₁ m - aY.qL.series c1 c1 m * (CX.l6 N Y m : ℂ)) := by ring
    have hre_err : |(gT_w F N P₁ m c1 c1 - aY.adw.DN N Y P₁ m +
        (aY.adw.DN N Y P₁ m - aY.qL.series c1 c1 m * (CX.l6 N Y m : ℂ))).re| ≤
        (d0 / 16) * kG.singular m * (N : ℝ) + (d0 / 16) * kG.singular m * (N : ℝ) :=
      (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add h11_sub1 h11_sub2))
    rw [← hsub_eq, Complex.sub_re] at hre_err
    linarith only [(abs_le.mp hre_err).1, h11_main]
  -- Step A2: Zero-density bounds on `sK P₁`
  have h6_le : (6 : ℝ) ≤ (N : ℝ) ^ (19 * θ₁) :=
    (div_le_one (by positivity : 0 < (N : ℝ) ^ (19 * θ₁))).mp (hN_6 N (by omega))
  let S_all := aY.iw.rG (aY.jR.sK P₁) N
  let S_lo := S_all.filter (fun i => |i.2.im| ≤ (P₁ : ℝ) ^ 4)
  let S_hi := S_all.filter (fun i => (P₁ : ℝ) ^ 4 < |i.2.im|)
  have hsK_mod : ∀ χ ∈ aY.jR.sK P₁, (χ.modulus : ℝ) ≤ (P₁ : ℝ) := fun χ hχ => by
    exact_mod_cast aY.jR.awb hχ
  have hS_lo_props :
      (∀ i ∈ S_lo, (i.1.modulus : ℝ) ≤ (P₁ : ℝ)) ∧
      (∀ i ∈ S_lo, 1 + |i.2.im| ≤ (N : ℝ) ^ (10 : ℝ)) ∧
      (∀ i ∈ S_lo, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1 - η₀ / Real.log (N : ℝ)) ∧
      (∀ i ∈ S_lo, i.1.L i.2 = 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi; exact (aY.iw.oN hN2r hsK_mod (Finset.mem_filter.mp hi).1).1
    · intro i hi; exact (aY.iw.oN hN2r hsK_mod (Finset.mem_filter.mp hi).1).2.1
    · intro i hi
      have hfm := Finset.mem_filter.mp hi
      have hm := (aY.iw.aDU (aY.jR.sK P₁) N i).mp hfm.1
      have hxd := jP.XD i.1 (1 / 10000) ((N : ℝ) ^ 6) i.2 hm.2
      refine ⟨by linarith [hxd.1], ?_⟩
      by_cases hquad_real : i.1.character ^ 2 = 1 ∧ i.2.im = 0
      · by_contra! hgt
        have hlt1 : i.2.re < 1 := by
          refine lt_of_le_of_ne hxd.2.1 ?_
          intro heq1
          have hiz : i.2 = 1 := Complex.ext heq1 hquad_real.2
          letI : NeZero i.1.modulus := ⟨i.1.positive.ne'⟩
          have hL1 : i.1.L 1 = 0 := by rw [← hiz]; exact hxd.2.2.2
          exact DirichletCharacter.LFunction_apply_one_ne_zero i.1.nontrivial hL1
        have hic : (i.2.re : ℂ) = i.2 := Complex.ext rfl hquad_real.2.symm
        have hLre : i.1.L (i.2.re : ℂ) = 0 := by rw [hic]; exact hxd.2.2.2
        exact hno ⟨i.1, hm.1, i.2.re, hgt, hlt1, hLre⟩
      · have hor : i.1.character ^ 2 ≠ 1 ∨ i.2.im ≠ 0 := not_and_or.mp hquad_real
        letI : NeZero i.1.modulus := ⟨i.1.positive.ne'⟩
        have hreg : Goldbach.regularizedL i.1.character i.2 = 0 := by
          simpa only [Goldbach.regularizedL, i.1.nontrivial, ite_false,
            OAI.Ostmann.PrimitiveComplexCharacter.L] using hxd.2.2.2
        have hp := hP_nr i.1.modulus i.1.character i.2 hreg hor
        have hlogH_le : Goldbach.logHeight i.1.modulus i.2.im ≤ 24 * θ₁ * Real.log (N : ℝ) := by
          have him4 : |i.2.im| ≤ (N : ℝ) ^ (4 * θ₁) := le_trans hfm.2 hP1_4_le
          have hqN : (i.1.modulus : ℝ) ≤ (N : ℝ) ^ θ₁ := (hsK_mod i.1 hm.1).trans hP1_le
          have h1N : 1 ≤ (N : ℝ) ^ (4 * θ₁) := Real.one_le_rpow hN1 (by positivity)
          have harg : 2 * (i.1.modulus : ℝ) * (2 + |i.2.im|) ≤ (N : ℝ) ^ (24 * θ₁) := by
            calc
              2 * (i.1.modulus : ℝ) * (2 + |i.2.im|)
                  ≤ 2 * (N : ℝ) ^ θ₁ * (3 * (N : ℝ) ^ (4 * θ₁)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hqN (by norm_num)) (by linarith)
                      (by positivity) (by positivity)
              _ = 6 * ((N : ℝ) ^ θ₁ * (N : ℝ) ^ (4 * θ₁)) := by ring
              _ ≤ (N : ℝ) ^ (19 * θ₁) * (N : ℝ) ^ (5 * θ₁) := by
                    rw [← Real.rpow_add hN0, show θ₁ + 4 * θ₁ = 5 * θ₁ by ring]
                    exact mul_le_mul_of_nonneg_right h6_le (by positivity)
              _ = (N : ℝ) ^ (24 * θ₁) := by rw [← Real.rpow_add hN0]; congr 1; ring
          have hm0' : (0 : ℝ) < i.1.modulus := Nat.cast_pos.mpr i.1.positive
          have hlg := Real.log_le_log (by positivity : 0 < 2 * (i.1.modulus : ℝ) * (2 + |i.2.im|)) harg
          simpa only [Goldbach.logHeight, Real.log_rpow hN0] using hlg
        have hlogH_pos : 0 < Goldbach.logHeight i.1.modulus i.2.im := by
          have hm1 : (1 : ℝ) ≤ i.1.modulus := by exact_mod_cast i.1.positive
          have harg4 : (4 : ℝ) ≤ 2 * (i.1.modulus : ℝ) * (2 + |i.2.im|) := by
            nlinarith [abs_nonneg i.2.im]
          have h1e : 1 < 2 * (i.1.modulus : ℝ) * (2 + |i.2.im|) := by linarith
          exact Real.log_pos h1e
        have hη_le : η₀ / Real.log (N : ℝ) ≤ c_P / Goldbach.logHeight i.1.modulus i.2.im := by
          rw [div_le_div_iff₀ hlog_pos hlogH_pos]
          calc
            η₀ * Goldbach.logHeight i.1.modulus i.2.im ≤ η₀ * (24 * θ₁ * Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogH_le (by linarith)
            _ = (24 * θ₁ * η₀) * Real.log (N : ℝ) := by ring
            _ ≤ c_P * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hθP hlog_pos.le
        linarith
    · intro i hi; exact (aY.iw.oN hN2r hsK_mod (Finset.mem_filter.mp hi).1).2.2.2.2
  have hS_hi_props :
      (∀ i ∈ S_hi, (i.1.modulus : ℝ) ≤ (P₁ : ℝ)) ∧
      (∀ i ∈ S_hi, (P₁ : ℝ) ^ 4 ≤ 1 + |i.2.im|) ∧
      (∀ i ∈ S_hi, 1 + |i.2.im| ≤ (N : ℝ) ^ (10 : ℝ)) ∧
      (∀ i ∈ S_hi, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1) ∧
      (∀ i ∈ S_hi, i.1.L i.2 = 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact (aY.iw.oN hN2r hsK_mod (Finset.mem_filter.mp hi).1).1
    · intro i hi; linarith [(Finset.mem_filter.mp hi).2]
    · intro i hi; exact (aY.iw.oN hN2r hsK_mod (Finset.mem_filter.mp hi).1).2.1
    · intro i hi; exact ⟨(aY.iw.oN hN2r hsK_mod (Finset.mem_filter.mp hi).1).2.2.1,
        (aY.iw.oN hN2r hsK_mod (Finset.mem_filter.mp hi).1).2.2.2.1⟩
    · intro i hi; exact (aY.iw.oN hN2r hsK_mod (Finset.mem_filter.mp hi).1).2.2.2.2
  have hhi_all := hhi N P₁ ((P₁ : ℝ) ^ 4) (by linarith) hP1_ge1 (le_self_pow₀ hP1_ge1 (by norm_num))
    hP1_4_2773 S_hi S_lo hS_hi_props.1 hS_hi_props.2.1 hS_hi_props.2.2.1 hS_hi_props.2.2.2.1
    hS_hi_props.2.2.2.2 hS_lo_props.1 hS_lo_props.2.1
    (fun i hi => ⟨(hS_lo_props.2.2.1 i hi).1, (hS_lo_props.2.2.1 i hi).2.trans (by linarith [show 0 ≤ η₀ / Real.log (N : ℝ) by positivity])⟩)
    hS_lo_props.2.2.2
  have hhi_self := hhi N P₁ ((P₁ : ℝ) ^ 4) (by linarith) hP1_ge1 (le_self_pow₀ hP1_ge1 (by norm_num))
    hP1_4_2773 S_hi S_hi hS_hi_props.1 hS_hi_props.2.1 hS_hi_props.2.2.1 hS_hi_props.2.2.2.1
    hS_hi_props.2.2.2.2 hS_hi_props.1 hS_hi_props.2.2.1 hS_hi_props.2.2.2.1 hS_hi_props.2.2.2.2
  have hrat_P1 : (P₁ : ℝ) / (P₁ : ℝ) ^ 4 ≤ 8 * (N : ℝ) ^ (-(3 * θ₁)) := by
    have heq : (P₁ : ℝ) / (P₁ : ℝ) ^ 4 = (P₁ : ℝ) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hP1_pos.le, Real.rpow_natCast]
      field_simp [hP1_pos.ne']
    rw [heq]
    calc
      (P₁ : ℝ) ^ (-3 : ℝ) ≤ ((N : ℝ) ^ θ₁ / 2) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hP1_half (by norm_num)
      _ = 8 * (N : ℝ) ^ (-(3 * θ₁)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hN0.le, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
        ring
  have hsplit_lin : ∀ w : OAI.Ostmann.PrimitiveComplexCharacter × ℂ → ℝ,
      (∀ i, 0 ≤ w i) →
      (∑ χ ∈ aY.jR.sK P₁, w (χ, 0) * aY.iw.f7 N P₁ χ) =
        ∑ χ ∈ aY.jR.sK P₁, ∑ ρ ∈ jP.tA χ (1 / 10000) ((N : ℝ) ^ 6), w (χ, 0) * aY.iw.g8 N P₁ (χ, ρ) := by
    intro w _
    apply Finset.sum_congr rfl
    intro χ _
    rw [aY.iw.f7, Finset.mul_sum]
  have hf7_w_bd : (∑ ψ ∈ aY.jR.sK P₁, (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₁ ψ) ≤
      C_aAW * Real.exp (-η₀ / 1000) + 8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁)) := by
    have heq : (∑ ψ ∈ aY.jR.sK P₁, (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₁ ψ) =
        ∑ i ∈ S_all, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₁ i := by
      symm
      convert aY.iw.N9 (aY.jR.sK P₁) (N : ℝ)
        (fun i => (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₁ i) using 1
      apply Finset.sum_congr rfl; intro ψ _; rw [aY.iw.f7, Finset.mul_sum]
    have hsplit : (∑ i ∈ S_all, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₁ i) =
        (∑ i ∈ S_lo, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₁ i) +
        (∑ i ∈ S_hi, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₁ i) := by
      simp only [S_lo, S_hi, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : |i.2.im| ≤ (P₁ : ℝ) ^ 4 <;> simp [h, not_le.mpr, not_lt.mpr]
    rw [heq, hsplit]
    have hlo := haAW N P₁ η₀ (by linarith) hP1_ge1 hP1_2773 (by linarith) S_lo
      hS_lo_props.1 hS_lo_props.2.1 hS_lo_props.2.2.1 hS_lo_props.2.2.2
    have hhi_w : (∑ i ∈ S_hi, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₁ i) ≤
        8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁)) := by
      have h1 : (∑ i ∈ S_hi, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₁ i) ≤
          (P₁ / (P₁ : ℝ) ^ 4) * Real.sqrt C_hi := hhi_all.2.2
      exact h1.trans ((mul_le_mul_of_nonneg_right hrat_P1 (Real.sqrt_nonneg _)).trans_eq (by ring))
    exact add_le_add hlo hhi_w
  have hf7_quad_bd : (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
      aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ * aY.iw.f7 N P₁ ψ) ≤
      C_aHv * Real.exp (-η₀ / 1000) + 24 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) := by
    have heq : (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
        aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ * aY.iw.f7 N P₁ ψ) =
        ∑ i ∈ S_all, ∑ j ∈ S_all, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j := by
      symm
      rw [aY.iw.N9]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.sum_comm]
      have h1 : (∑ j ∈ S_all, ∑ ρ ∈ jP.tA χ (1 / 10000) ((N : ℝ) ^ 6),
          aY.iw.bY χ.modulus j.1.modulus * aY.iw.g8 N P₁ (χ, ρ) * aY.iw.g8 N P₁ j) =
          ∑ j ∈ S_all, aY.iw.bY χ.modulus j.1.modulus * aY.iw.f7 N P₁ χ * aY.iw.g8 N P₁ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [aY.iw.f7, Finset.mul_sum, Finset.sum_mul]
      rw [h1, aY.iw.N9]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [show aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ * aY.iw.f7 N P₁ ψ =
          aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ *
            ∑ ρ' ∈ jP.tA ψ (1 / 10000) ((N : ℝ) ^ 6), aY.iw.g8 N P₁ (ψ, ρ') from rfl, Finset.mul_sum]
    have hsplit_inner : ∀ i ∈ S_all, (∑ j ∈ S_all, aY.iw.bY i.1.modulus j.1.modulus *
        aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) =
        (∑ j ∈ S_lo, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) +
        (∑ j ∈ S_hi, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) := by
      intro i _
      simp only [S_lo, S_hi, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases h : |j.2.im| ≤ (P₁ : ℝ) ^ 4 <;> simp [h, not_le.mpr, not_lt.mpr]
    have hsplit_outer : ∀ f : OAI.Ostmann.PrimitiveComplexCharacter × ℂ → ℝ,
        (∑ i ∈ S_all, f i) = (∑ i ∈ S_lo, f i) + (∑ i ∈ S_hi, f i) := by
      intro f
      simp only [S_lo, S_hi, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : |i.2.im| ≤ (P₁ : ℝ) ^ 4 <;> simp [h, not_le.mpr, not_lt.mpr]
    rw [heq]
    have hsum_eq : (∑ i ∈ S_all, ∑ j ∈ S_all,
        aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) =
        (∑ i ∈ S_lo, ∑ j ∈ S_lo, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) +
        (∑ i ∈ S_lo, ∑ j ∈ S_hi, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) +
        (∑ i ∈ S_hi, ∑ j ∈ S_lo, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) +
        (∑ i ∈ S_hi, ∑ j ∈ S_hi, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) := by
      have ha : ∀ i ∈ S_all, (∑ j ∈ S_all, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) =
          _ := hsplit_inner
      rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, hsplit_outer, hsplit_outer]
      ring
    rw [hsum_eq]
    have hll := haHv N P₁ η₀ (by linarith) hP1_ge1 hP1_2773 (by linarith) S_lo S_lo
      hS_lo_props.1 hS_lo_props.2.1 hS_lo_props.2.2.1 hS_lo_props.2.2.2
      hS_lo_props.1 hS_lo_props.2.1
      (fun i hi => ⟨(hS_lo_props.2.2.1 i hi).1, (hS_lo_props.2.2.1 i hi).2.trans (by linarith [show 0 ≤ η₀ / Real.log (N : ℝ) by positivity])⟩)
      hS_lo_props.2.2.2
    have hhl : (∑ i ∈ S_hi, ∑ j ∈ S_lo, aY.iw.bY i.1.modulus j.1.modulus *
        aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) ≤ 8 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) :=
      hhi_all.1.trans ((mul_le_mul_of_nonneg_right hrat_P1 (by linarith)).trans_eq (by ring))
    have hlh : (∑ i ∈ S_lo, ∑ j ∈ S_hi, aY.iw.bY i.1.modulus j.1.modulus *
        aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) ≤ 8 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) := by
      rw [Finset.sum_comm]
      calc
        ∑ j ∈ S_hi, ∑ i ∈ S_lo, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j
            = ∑ j ∈ S_hi, ∑ i ∈ S_lo, aY.iw.bY j.1.modulus i.1.modulus * aY.iw.g8 N P₁ j * aY.iw.g8 N P₁ i := by
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro i _
              rw [aY.iw.aoa]; ring
        _ ≤ 8 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) := hhl
    have hhh : (∑ i ∈ S_hi, ∑ j ∈ S_hi, aY.iw.bY i.1.modulus j.1.modulus *
        aY.iw.g8 N P₁ i * aY.iw.g8 N P₁ j) ≤ 8 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) := by
      have hsq_le : ((P₁ : ℝ) / (P₁ : ℝ) ^ 4) ^ 2 ≤ (P₁ : ℝ) / (P₁ : ℝ) ^ 4 := by
        have h0 : 0 ≤ (P₁ : ℝ) / (P₁ : ℝ) ^ 4 := by positivity
        have h1 : (P₁ : ℝ) / (P₁ : ℝ) ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr (le_self_pow₀ hP1_ge1 (by norm_num))
        nlinarith
      exact hhi_self.2.1.trans ((mul_le_mul_of_nonneg_right (hsq_le.trans hrat_P1) (by linarith)).trans_eq (by ring))
    linarith only [hll, hhl, hlh, hhh]
  -- Step A3: Bound mixed and quadratic gT_w sums
  have hSw_bd : ∀ χ ∈ aY.jR.sK P₁,
      aY.jR.g5 (S_w_char F χ.character) ((P₁ : ℝ) / ((χ.modulus : ℝ) * N)) ≤
        C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₁ χ + aY.iw.primeError N P₁ χ) := by
    intro χ hχ
    exact hSw χ N Y P₁ hN2 hlog_ge1 hY4 hYN hKY hP1_ge1 (hsK_mod χ hχ) hP1_leN
  have h3th_bd := hN_3th N (by omega)
  have herr_sum_P : (P₁ : ℝ) * (∑ χ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ χ) ≤ ε_err := by
    have hle := mul_le_mul_of_nonneg_left (sum_primeError_le hN1 hP1_ge1 (aY.jR.sK P₁) hsK_mod) hP1_pos.le
    have hpow3 : (P₁ : ℝ) * (P₁ : ℝ) ^ 2 ≤ (N : ℝ) ^ (3 * θ₁) := by
      calc
        (P₁ : ℝ) * (P₁ : ℝ) ^ 2 ≤ (N : ℝ) ^ θ₁ * ((N : ℝ) ^ θ₁) ^ 2 :=
          mul_le_mul hP1_le (pow_le_pow_left₀ hP1_pos.le hP1_le 2) (by positivity) (by positivity)
        _ = (N : ℝ) ^ (3 * θ₁) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ θ₁), ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]; congr 1; ring
    have hadd : (N : ℝ) ^ (3 * θ₁) * (N : ℝ) ^ (-2499 / 5000 : ℝ) = (N : ℝ) ^ (-(2499 / 5000 - 3 * θ₁)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    calc
      (P₁ : ℝ) * ∑ χ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ χ
          ≤ (P₁ : ℝ) * (P₁ : ℝ) ^ 2 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
            exact hle.trans_eq (by ring)
      _ ≤ (N : ℝ) ^ (3 * θ₁) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by gcongr
      _ = (N : ℝ) ^ (-(2499 / 5000 - 3 * θ₁)) * (Real.log (N : ℝ)) ^ 3 := by rw [hadd]
      _ ≤ ε_err := hNerr_bd
  have herr_sum : (∑ χ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ χ) ≤ ε_err := by
    have h1 : (∑ χ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ χ) ≤
        (P₁ : ℝ) * ∑ χ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ χ :=
      le_mul_of_one_le_left (Finset.sum_nonneg fun χ _ => aY.iw.Yk hN1 hP1_pos.le χ) hP1_ge1
    exact h1.trans herr_sum_P
  have herr_w_sum : (∑ ψ ∈ aY.jR.sK P₁, (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.primeError N P₁ ψ) ≤
      ε_err := by
    have hle := sum_primeError_weighted_le hN1 hP1_ge1 (aY.jR.sK P₁) hsK_mod
    have hle2 : (P₁ : ℝ) ^ 2 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
        (N : ℝ) ^ (-(2499 / 5000 - 3 * θ₁)) * (Real.log (N : ℝ)) ^ 3 := by
      have hpow2 : (P₁ : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 * θ₁) := by
        calc
          (P₁ : ℝ) ^ 2 ≤ ((N : ℝ) ^ θ₁) ^ 2 := pow_le_pow_left₀ hP1_pos.le hP1_le 2
          _ = (N : ℝ) ^ (2 * θ₁) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; ring
      have hadd : (N : ℝ) ^ (2 * θ₁) * (N : ℝ) ^ (-2499 / 5000 : ℝ) = (N : ℝ) ^ (-(2499 / 5000 - 2 * θ₁)) := by
        rw [← Real.rpow_add hN0]; congr 1; ring
      have hmono : (N : ℝ) ^ (-(2499 / 5000 - 2 * θ₁)) ≤ (N : ℝ) ^ (-(2499 / 5000 - 3 * θ₁)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc
        (P₁ : ℝ) ^ 2 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3
            ≤ (N : ℝ) ^ (2 * θ₁) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by gcongr
        _ = (N : ℝ) ^ (-(2499 / 5000 - 2 * θ₁)) * (Real.log (N : ℝ)) ^ 3 := by rw [hadd]
        _ ≤ (N : ℝ) ^ (-(2499 / 5000 - 3 * θ₁)) * (Real.log (N : ℝ)) ^ 3 := by gcongr
    exact hle.trans (hle2.trans hNerr_bd)
  have hm_norm_right : ‖∑ ψ ∈ aY.jR.sK P₁, gT_w F N P₁ m (1 : DirichletCharacter ℂ 1) ψ.character‖ ≤
      4 * aY.jR.rJ * C_Sw * kG.singular m * (N : ℝ) *
        ((C_aAW * Real.exp (-η₀ / 1000) + 8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁))) + ε_err) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ ψ ∈ aY.jR.sK P₁, ‖gT_w F N P₁ m (1 : DirichletCharacter ℂ 1) ψ.character‖
          ≤ ∑ ψ ∈ aY.jR.sK P₁,
              aY.jR.rJ * (2 * kG.singular m) * (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) *
                ((2 * Real.sqrt (N : ℝ)) *
                  (C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₁ ψ + aY.iw.primeError N P₁ ψ))) := by
            apply Finset.sum_le_sum
            intro ψ hψ
            letI : NeZero ψ.modulus := ⟨ψ.positive.ne'⟩
            have hng := norm_gT_w_le F N P₁ m (by omega) hm0 he
              (1 : DirichletCharacter ℂ 1) ψ.character isPrimitive_one_level_one ψ.primitive
            have hoF_le : aY.iw.oF m 1 ψ.modulus ≤ (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) :=
              (oF_le_bY m 1 ψ.modulus).trans_eq (bY_one_right ψ.modulus ψ.positive)
            have hlcm : Nat.lcm 1 ψ.modulus = ψ.modulus := Nat.lcm_one_left ψ.modulus
            have hq_ge1 : (1 : ℝ) ≤ ψ.modulus := by exact_mod_cast ψ.positive
            have hh1 : (P₁ : ℝ) / ((Nat.lcm 1 ψ.modulus : ℝ) * N) ≤ (P₁ : ℝ) / (N : ℝ) := by
              rw [hlcm]
              exact div_le_div_of_nonneg_left hP1_pos.le hN0 (by nlinarith)
            have hg1 : aY.jR.g5 (S_w_char F (1 : DirichletCharacter ℂ 1))
                ((P₁ : ℝ) / ((Nat.lcm 1 ψ.modulus : ℝ) * N)) ≤ 2 * Real.sqrt (N : ℝ) :=
              (aY.jR.DB (continuous_S_w_char F _) hh1).trans hSw1_bd
            have hg2 : aY.jR.g5 (S_w_char F ψ.character)
                ((P₁ : ℝ) / ((Nat.lcm 1 ψ.modulus : ℝ) * N)) ≤
                C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₁ ψ + aY.iw.primeError N P₁ ψ) := by
              rw [hlcm]; exact hSw_bd ψ hψ
            have hleft : aY.jR.rJ * aY.d5.c8 m * aY.iw.oF m 1 ψ.modulus ≤
                aY.jR.rJ * (2 * kG.singular m) * (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd hrJ.le) hoF_le (aY.iw.aOd m 1 ψ.modulus) (by positivity)
            exact hng.trans (mul_le_mul hleft (mul_le_mul hg1 hg2 (aY.jR.oX _ _) (by positivity))
              (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _)) (by positivity))
      _ = 4 * aY.jR.rJ * C_Sw * kG.singular m * (N : ℝ) *
            ((∑ ψ ∈ aY.jR.sK P₁, (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₁ ψ) +
              (∑ ψ ∈ aY.jR.sK P₁, (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.primeError N P₁ ψ)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ψ _
            have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hN0.le
            calc
              aY.jR.rJ * (2 * kG.singular m) * (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) *
                  (2 * Real.sqrt (N : ℝ) * (C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₁ ψ + aY.iw.primeError N P₁ ψ)))
                  = 4 * aY.jR.rJ * C_Sw * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                      ((ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₁ ψ +
                        (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.primeError N P₁ ψ) := by ring
              _ = 4 * aY.jR.rJ * C_Sw * kG.singular m * (N : ℝ) *
                    ((ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₁ ψ +
                      (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.primeError N P₁ ψ) := by
                    rw [hsqN]
      _ ≤ _ := by gcongr
  have hm_norm_left : ‖∑ χ ∈ aY.jR.sK P₁, gT_w F N P₁ m χ.character (1 : DirichletCharacter ℂ 1)‖ ≤
      4 * aY.jR.rJ * C_Sw * kG.singular m * (N : ℝ) *
        ((C_aAW * Real.exp (-η₀ / 1000) + 8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁))) + ε_err) := by
    have hsym : (∑ χ ∈ aY.jR.sK P₁, gT_w F N P₁ m χ.character (1 : DirichletCharacter ℂ 1)) =
        ∑ ψ ∈ aY.jR.sK P₁, gT_w F N P₁ m (1 : DirichletCharacter ℂ 1) ψ.character := by
      apply Finset.sum_congr rfl; intro χ _
      exact gT_w_symm F N P₁ m χ.character (1 : DirichletCharacter ℂ 1)
    rw [hsym]
    exact hm_norm_right
  have hf7_total_P : (∑ χ ∈ aY.jR.sK P₁, aY.iw.f7 N P₁ χ) ≤ (P₁ : ℝ) * (C_aAW + 1) := by
    have h1 := sum_f7_le_P_mul hN0.le hP1_pos.le (aY.jR.sK P₁) hsK_mod
    have hle1 : C_aAW * Real.exp (-η₀ / 1000) + 8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁)) ≤ C_aAW + 1 := by
      have hexp : Real.exp (-η₀ / 1000) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hη0])
      have h2 : 8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁)) ≤ 1 := by
        calc
          8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁)) ≤ 8 * Real.sqrt C_hi * ε_3th := by gcongr
          _ ≤ 8 * Real.sqrt C_hi * (1 / (64 * Real.sqrt C_hi)) := by gcongr; exact min_le_left _ _
          _ = 1 / 8 := by field_simp [(Real.sqrt_pos.mpr hC_hi0).ne']; norm_num
          _ ≤ 1 := by norm_num
      nlinarith only [hC_aAW, hexp, h2]
    exact h1.trans (mul_le_mul_of_nonneg_left (hf7_w_bd.trans hle1) hP1_pos.le)
  have hq_norm : ‖∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁, gT_w F N P₁ m χ.character ψ.character‖ ≤
      2 * aY.jR.rJ * C_Sw ^ 2 * kG.singular m * (N : ℝ) *
        (C_aHv * Real.exp (-η₀ / 1000) + 24 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) +
          (2 * (C_aAW + 1) + 1) * ε_err) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ χ ∈ aY.jR.sK P₁, ‖∑ ψ ∈ aY.jR.sK P₁, gT_w F N P₁ m χ.character ψ.character‖
          ≤ ∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
              aY.jR.rJ * (2 * kG.singular m) * aY.iw.bY χ.modulus ψ.modulus *
                (C_Sw ^ 2 * (N : ℝ) * (aY.iw.f7 N P₁ χ + aY.iw.primeError N P₁ χ) *
                  (aY.iw.f7 N P₁ ψ + aY.iw.primeError N P₁ ψ)) := by
            apply Finset.sum_le_sum; intro χ hχ
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
            intro ψ hψ
            letI : NeZero χ.modulus := ⟨χ.positive.ne'⟩
            letI : NeZero ψ.modulus := ⟨ψ.positive.ne'⟩
            have hng := norm_gT_w_le F N P₁ m (by omega) hm0 he χ.character ψ.character χ.primitive ψ.primitive
            have hh1 : (P₁ : ℝ) / ((Nat.lcm χ.modulus ψ.modulus : ℝ) * N) ≤ (P₁ : ℝ) / ((χ.modulus : ℝ) * N) := by
              refine div_le_div_of_nonneg_left hP1_pos.le (mul_pos (by exact_mod_cast χ.positive) hN0) ?_
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos χ.positive ψ.positive) (Nat.dvd_lcm_left _ _))
                hN0.le
            have hh2 : (P₁ : ℝ) / ((Nat.lcm χ.modulus ψ.modulus : ℝ) * N) ≤ (P₁ : ℝ) / ((ψ.modulus : ℝ) * N) := by
              refine div_le_div_of_nonneg_left hP1_pos.le (mul_pos (by exact_mod_cast ψ.positive) hN0) ?_
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos χ.positive ψ.positive) (Nat.dvd_lcm_right _ _))
                hN0.le
            have hg1 := (aY.jR.DB (continuous_S_w_char F _) hh1).trans (hSw_bd χ hχ)
            have hg2 := (aY.jR.DB (continuous_S_w_char F _) hh2).trans (hSw_bd ψ hψ)
            have hleft : aY.jR.rJ * aY.d5.c8 m * aY.iw.oF m χ.modulus ψ.modulus ≤
                aY.jR.rJ * (2 * kG.singular m) * aY.iw.bY χ.modulus ψ.modulus :=
              mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd hrJ.le) (oF_le_bY m χ.modulus ψ.modulus)
                (aY.iw.aOd m χ.modulus ψ.modulus) (by positivity)
            have hprod : aY.jR.g5 (S_w_char F χ.character) ((P₁ : ℝ) / ((Nat.lcm χ.modulus ψ.modulus : ℝ) * N)) *
                  aY.jR.g5 (S_w_char F ψ.character) ((P₁ : ℝ) / ((Nat.lcm χ.modulus ψ.modulus : ℝ) * N)) ≤
                C_Sw ^ 2 * (N : ℝ) * (aY.iw.f7 N P₁ χ + aY.iw.primeError N P₁ χ) *
                  (aY.iw.f7 N P₁ ψ + aY.iw.primeError N P₁ ψ) := by
              have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hN0.le
              have hsw1_nn : 0 ≤ C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₁ χ + aY.iw.primeError N P₁ χ) :=
                mul_nonneg (mul_nonneg hC_Sw.le (Real.sqrt_nonneg _))
                  (add_nonneg (aY.iw.Nt hN0.le hP1_pos.le χ) (aY.iw.Yk hN1 hP1_pos.le χ))
              have hprod1 := mul_le_mul hg1 hg2 (aY.jR.oX _ _) hsw1_nn
              refine hprod1.trans_eq ?_
              rw [show C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₁ χ + aY.iw.primeError N P₁ χ) *
                  (C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₁ ψ + aY.iw.primeError N P₁ ψ)) =
                  C_Sw ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                    (aY.iw.f7 N P₁ χ + aY.iw.primeError N P₁ χ) *
                    (aY.iw.f7 N P₁ ψ + aY.iw.primeError N P₁ ψ) by ring, hsqN]
            have hbY_nn : 0 ≤ aY.iw.bY χ.modulus ψ.modulus := by unfold aY.iw.bY; positivity
            exact hng.trans (mul_le_mul hleft hprod (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))
              (mul_nonneg (mul_nonneg hrJ.le (mul_nonneg (by norm_num) hsing_pos.le)) hbY_nn))
      _ = 2 * aY.jR.rJ * C_Sw ^ 2 * kG.singular m * (N : ℝ) *
            ((∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ * aY.iw.f7 N P₁ ψ) +
              (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ * aY.iw.primeError N P₁ ψ) +
              (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₁ χ * aY.iw.f7 N P₁ ψ) +
              (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₁ χ * aY.iw.primeError N P₁ ψ)) := by
            have hterm : ∀ χ ∈ aY.jR.sK P₁, ∀ ψ ∈ aY.jR.sK P₁,
                aY.jR.rJ * (2 * kG.singular m) * aY.iw.bY χ.modulus ψ.modulus *
                  (C_Sw ^ 2 * (N : ℝ) * (aY.iw.f7 N P₁ χ + aY.iw.primeError N P₁ χ) *
                    (aY.iw.f7 N P₁ ψ + aY.iw.primeError N P₁ ψ)) =
                2 * aY.jR.rJ * C_Sw ^ 2 * kG.singular m * (N : ℝ) *
                  (aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ * aY.iw.f7 N P₁ ψ +
                    aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ * aY.iw.primeError N P₁ ψ +
                    aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₁ χ * aY.iw.f7 N P₁ ψ +
                    aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₁ χ * aY.iw.primeError N P₁ ψ) :=
              fun χ _ ψ _ => by ring
            rw [Finset.sum_congr rfl (fun χ hχ => Finset.sum_congr rfl (fun ψ hψ => hterm χ hχ ψ hψ))]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hcross1 : (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ * aY.iw.primeError N P₁ ψ) ≤
                (C_aAW + 1) * ε_err := by
              calc
                _ ≤ ∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁, aY.iw.f7 N P₁ χ * aY.iw.primeError N P₁ ψ := by
                      apply Finset.sum_le_sum; intro χ _; apply Finset.sum_le_sum; intro ψ _
                      have h1 : aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ ≤ aY.iw.f7 N P₁ χ :=
                        mul_le_of_le_one_left (aY.iw.Nt hN0.le hP1_pos.le χ) (bY_le_one χ.modulus ψ.modulus)
                      exact mul_le_mul_of_nonneg_right h1 (aY.iw.Yk hN1 hP1_pos.le ψ)
                _ = (∑ χ ∈ aY.jR.sK P₁, aY.iw.f7 N P₁ χ) * (∑ ψ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ ψ) := by
                      rw [Finset.sum_mul_sum]
                _ ≤ ((P₁ : ℝ) * (C_aAW + 1)) * (∑ ψ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ ψ) :=
                      mul_le_mul_of_nonneg_right hf7_total_P (Finset.sum_nonneg fun _ _ => aY.iw.Yk hN1 hP1_pos.le _)
                _ = (C_aAW + 1) * ((P₁ : ℝ) * ∑ ψ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ ψ) := by ring
                _ ≤ (C_aAW + 1) * ε_err := mul_le_mul_of_nonneg_left herr_sum_P (by positivity)
            have hcross2 : (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₁ χ * aY.iw.f7 N P₁ ψ) ≤
                (C_aAW + 1) * ε_err := by
              rw [Finset.sum_comm]
              calc
                _ = ∑ ψ ∈ aY.jR.sK P₁, ∑ χ ∈ aY.jR.sK P₁,
                    aY.iw.bY ψ.modulus χ.modulus * aY.iw.f7 N P₁ ψ * aY.iw.primeError N P₁ χ := by
                      apply Finset.sum_congr rfl; intro ψ _
                      apply Finset.sum_congr rfl; intro χ _
                      rw [aY.iw.aoa]; ring
                _ ≤ _ := hcross1
            have herr_sq : (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₁ χ * aY.iw.primeError N P₁ ψ) ≤
                1 * ε_err := by
              have hε1 : ε_err ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
              calc
                _ ≤ ∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ χ * aY.iw.primeError N P₁ ψ := by
                      apply Finset.sum_le_sum; intro χ _; apply Finset.sum_le_sum; intro ψ _
                      have h1 : aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₁ χ ≤ aY.iw.primeError N P₁ χ :=
                        mul_le_of_le_one_left (aY.iw.Yk hN1 hP1_pos.le χ) (bY_le_one χ.modulus ψ.modulus)
                      exact mul_le_mul_of_nonneg_right h1 (aY.iw.Yk hN1 hP1_pos.le ψ)
                _ = (∑ χ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ χ) *
                      (∑ ψ ∈ aY.jR.sK P₁, aY.iw.primeError N P₁ ψ) := by rw [Finset.sum_mul_sum]
                _ ≤ ε_err * ε_err := mul_le_mul herr_sum herr_sum
                      (Finset.sum_nonneg fun _ _ => aY.iw.Yk hN1 hP1_pos.le _) hε_err.le
                _ ≤ 1 * ε_err := mul_le_mul_of_nonneg_right hε1 hε_err.le
            have hsum_lin :
                (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                    aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ * aY.iw.f7 N P₁ ψ) +
                  (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                    aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₁ χ * aY.iw.primeError N P₁ ψ) +
                  (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                    aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₁ χ * aY.iw.f7 N P₁ ψ) +
                  (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁,
                    aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₁ χ * aY.iw.primeError N P₁ ψ) ≤
                  C_aHv * Real.exp (-η₀ / 1000) + 24 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) +
                    (2 * (C_aAW + 1) + 1) * ε_err := by
              linarith only [hf7_quad_bd, hcross1, hcross2, herr_sq]
            exact hsum_lin
  have hm_total : ‖∑ ψ ∈ aY.jR.sK P₁, gT_w F N P₁ m (1 : DirichletCharacter ℂ 1) ψ.character‖ +
      ‖∑ χ ∈ aY.jR.sK P₁, gT_w F N P₁ m χ.character (1 : DirichletCharacter ℂ 1)‖ +
      ‖∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁, gT_w F N P₁ m χ.character ψ.character‖ ≤
      (d0 / 4) * kG.singular m * (N : ℝ) := by
    let D_hi : ℝ := 8 * aY.jR.rJ * C_Sw * Real.sqrt C_hi + 32 * aY.jR.rJ * C_Sw ^ 2 * C_hi
    have hD_hi : 0 < D_hi := by positivity
    have hC1 : 8 * aY.jR.rJ * C_Sw * C_aAW * Real.exp (-η₀ / 1000) ≤ d0 / 32 := by linarith only [hη_mix]
    have hC2 : 8 * aY.jR.rJ * C_Sw * (8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁))) ≤ d0 / 64 := by
      have hm1 : ε_3th ≤ d0 / (512 * D_hi) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : 8 * aY.jR.rJ * C_Sw * (8 * Real.sqrt C_hi) ≤ 8 * D_hi := by
        have hp : 0 ≤ 32 * aY.jR.rJ * C_Sw ^ 2 * C_hi := by positivity
        dsimp [D_hi]; linarith only [hp]
      calc
        8 * aY.jR.rJ * C_Sw * (8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁)))
            = (8 * aY.jR.rJ * C_Sw * (8 * Real.sqrt C_hi)) * (N : ℝ) ^ (-(3 * θ₁)) := by ring
        _ ≤ (8 * D_hi) * (d0 / (512 * D_hi)) :=
            mul_le_mul h1 (h3th_bd.trans hm1) (by positivity) (by positivity)
        _ = d0 / 64 := by field_simp [hD_hi.ne']; norm_num
    have hC3 : 8 * aY.jR.rJ * C_Sw * ε_err ≤ d0 / 64 := by
      have hm1 : ε_err ≤ d0 / (512 * aY.jR.rJ * C_Sw) := (min_le_right _ _).trans (min_le_left _ _)
      have hh := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 8 * aY.jR.rJ * C_Sw)
      refine hh.trans_eq (by field_simp [hrJ.ne', hC_Sw.ne']; norm_num)
    have hQ2 : 2 * aY.jR.rJ * C_Sw ^ 2 * (24 * C_hi * (N : ℝ) ^ (-(3 * θ₁))) ≤ d0 / 32 := by
      have hm1 : ε_3th ≤ d0 / (512 * D_hi) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : 48 * aY.jR.rJ * C_Sw ^ 2 * C_hi ≤ 16 * D_hi := by
        have hp1 : 0 ≤ 8 * aY.jR.rJ * C_Sw * Real.sqrt C_hi := by positivity
        have hp2 : 0 ≤ aY.jR.rJ * C_Sw ^ 2 * C_hi := by positivity
        dsimp [D_hi]; linarith only [hp1, hp2]
      calc
        2 * aY.jR.rJ * C_Sw ^ 2 * (24 * C_hi * (N : ℝ) ^ (-(3 * θ₁)))
            = (48 * aY.jR.rJ * C_Sw ^ 2 * C_hi) * (N : ℝ) ^ (-(3 * θ₁)) := by ring
        _ ≤ (16 * D_hi) * (d0 / (512 * D_hi)) :=
            mul_le_mul h1 (h3th_bd.trans hm1) (by positivity) (by positivity)
        _ = d0 / 32 := by field_simp [hD_hi.ne']; norm_num
    have hQ3 : 2 * aY.jR.rJ * C_Sw ^ 2 * ((2 * (C_aAW + 1) + 1) * ε_err) ≤ d0 / 32 := by
      let D_e : ℝ := aY.jR.rJ * C_Sw ^ 2 * (C_aAW + 2)
      have hD_e : 0 < D_e := by positivity
      have hm1 : ε_err ≤ d0 / (512 * D_e) := by
        have h1 : ε_err ≤ d0 / (512 * aY.jR.rJ * C_Sw ^ 2 * (C_aAW + 2)) :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        rw [show 512 * D_e = 512 * aY.jR.rJ * C_Sw ^ 2 * (C_aAW + 2) by dsimp [D_e]; ring]
        exact h1
      have h1 : 2 * aY.jR.rJ * C_Sw ^ 2 * (2 * (C_aAW + 1) + 1) ≤ 16 * D_e := by
        have hp : 0 ≤ aY.jR.rJ * C_Sw ^ 2 := by positivity
        have hc : 2 * (2 * (C_aAW + 1) + 1) ≤ 16 * (C_aAW + 2) := by linarith only [hC_aAW]
        dsimp [D_e]
        calc
          2 * aY.jR.rJ * C_Sw ^ 2 * (2 * (C_aAW + 1) + 1)
              = (aY.jR.rJ * C_Sw ^ 2) * (2 * (2 * (C_aAW + 1) + 1)) := by ring
          _ ≤ (aY.jR.rJ * C_Sw ^ 2) * (16 * (C_aAW + 2)) := mul_le_mul_of_nonneg_left hc hp
          _ = 16 * (aY.jR.rJ * C_Sw ^ 2 * (C_aAW + 2)) := by ring
      calc
        2 * aY.jR.rJ * C_Sw ^ 2 * ((2 * (C_aAW + 1) + 1) * ε_err)
            = (2 * aY.jR.rJ * C_Sw ^ 2 * (2 * (C_aAW + 1) + 1)) * ε_err := by ring
        _ ≤ (16 * D_e) * (d0 / (512 * D_e)) :=
            mul_le_mul h1 hm1 hε_err.le (by positivity)
        _ = d0 / 32 := by field_simp [hD_e.ne']; norm_num
    have hcomb_m : 8 * aY.jR.rJ * C_Sw * ((C_aAW * Real.exp (-η₀ / 1000) +
        8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁))) + ε_err) ≤ d0 / 8 := by
      have hmeq : 8 * aY.jR.rJ * C_Sw * ((C_aAW * Real.exp (-η₀ / 1000) +
          8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁))) + ε_err) =
          8 * aY.jR.rJ * C_Sw * C_aAW * Real.exp (-η₀ / 1000) +
          8 * aY.jR.rJ * C_Sw * (8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁))) +
          8 * aY.jR.rJ * C_Sw * ε_err := by ring
      rw [hmeq]
      linarith only [hC1, hC2, hC3, hd0]
    have hcomb_q : 2 * aY.jR.rJ * C_Sw ^ 2 * (C_aHv * Real.exp (-η₀ / 1000) +
        24 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) + (2 * (C_aAW + 1) + 1) * ε_err) ≤ d0 / 8 := by
      have hqeq : 2 * aY.jR.rJ * C_Sw ^ 2 * (C_aHv * Real.exp (-η₀ / 1000) +
          24 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) + (2 * (C_aAW + 1) + 1) * ε_err) =
          2 * aY.jR.rJ * C_Sw ^ 2 * C_aHv * Real.exp (-η₀ / 1000) +
          2 * aY.jR.rJ * C_Sw ^ 2 * (24 * C_hi * (N : ℝ) ^ (-(3 * θ₁))) +
          2 * aY.jR.rJ * C_Sw ^ 2 * ((2 * (C_aAW + 1) + 1) * ε_err) := by ring
      rw [hqeq]
      linarith only [hη_quad, hQ2, hQ3, hd0]
    have hsingN : 0 ≤ kG.singular m * (N : ℝ) := by positivity
    have h_m_mul : 8 * aY.jR.rJ * C_Sw * kG.singular m * (N : ℝ) *
        ((C_aAW * Real.exp (-η₀ / 1000) + 8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁))) + ε_err) ≤
        (d0 / 8) * kG.singular m * (N : ℝ) := by
      calc
        _ = (8 * aY.jR.rJ * C_Sw * ((C_aAW * Real.exp (-η₀ / 1000) +
              8 * Real.sqrt C_hi * (N : ℝ) ^ (-(3 * θ₁))) + ε_err)) * (kG.singular m * (N : ℝ)) := by ring
        _ ≤ (d0 / 8) * (kG.singular m * (N : ℝ)) := mul_le_mul_of_nonneg_right hcomb_m hsingN
        _ = (d0 / 8) * kG.singular m * (N : ℝ) := by ring
    have h_q_mul : 2 * aY.jR.rJ * C_Sw ^ 2 * kG.singular m * (N : ℝ) *
        (C_aHv * Real.exp (-η₀ / 1000) + 24 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) + (2 * (C_aAW + 1) + 1) * ε_err) ≤
        (d0 / 8) * kG.singular m * (N : ℝ) := by
      calc
        _ = (2 * aY.jR.rJ * C_Sw ^ 2 * (C_aHv * Real.exp (-η₀ / 1000) +
              24 * C_hi * (N : ℝ) ^ (-(3 * θ₁)) + (2 * (C_aAW + 1) + 1) * ε_err)) *
            (kG.singular m * (N : ℝ)) := by ring
        _ ≤ (d0 / 8) * (kG.singular m * (N : ℝ)) := mul_le_mul_of_nonneg_right hcomb_q hsingN
        _ = (d0 / 8) * kG.singular m * (N : ℝ) := by ring
    linarith only [hm_norm_right, hm_norm_left, hq_norm, h_m_mul, h_q_mul]
  rw [hdecomp, Complex.add_re, Complex.add_re, Complex.add_re]
  have hr1 := (abs_le.mp (Complex.abs_re_le_norm (∑ ψ ∈ aY.jR.sK P₁, gT_w F N P₁ m (1 : DirichletCharacter ℂ 1) ψ.character))).1
  have hr2 := (abs_le.mp (Complex.abs_re_le_norm (∑ χ ∈ aY.jR.sK P₁, gT_w F N P₁ m χ.character (1 : DirichletCharacter ℂ 1)))).1
  have hr3 := (abs_le.mp (Complex.abs_re_le_norm (∑ χ ∈ aY.jR.sK P₁, ∑ ψ ∈ aY.jR.sK P₁, gT_w F N P₁ m χ.character ψ.character))).1
  linarith only [h11_re, hr1, hr2, hr3, hm_total]

set_option maxHeartbeats 4000000 in
private lemma major_arcs_branch_B_zeros (η₀ θ₁ c_DH c'_DH C_aHv C_aAW δ_B : ℝ)
    (hη0 : 1 ≤ η₀) (hθ0 : 0 < θ₁) (hθ16 : 16 * θ₁ ≤ 1 / 1000)
    (hcDH : 0 < c_DH) (hcDH' : 0 < c'_DH)
    (hDH2 : ∀ (χ₁ χ₂ : OAI.Ostmann.PrimitiveComplexCharacter) (β₁ : ℝ) (ρ₀ : ℂ) (T : ℝ),
      χ₁.character ^ 2 = 1 → β₁ < 1 → χ₁.L (β₁ : ℂ) = 0 →
      0 < ρ₀.re → χ₂.L ρ₀ = 0 → ¬(χ₂ = χ₁ ∧ ρ₀ = (β₁ : ℂ)) →
      0 ≤ T → |ρ₀.im| ≤ T →
        min (1 / 8 : ℝ)
          (c_DH / Goldbach.logHeight (max χ₁.modulus χ₂.modulus) T *
            Real.log (c'_DH / ((1 - β₁) * Goldbach.logHeight (max χ₁.modulus χ₂.modulus) T))) ≤ 1 - ρ₀.re)
    (hθ_exp : 24 * θ₁ * η₀ ≤ c'_DH * Real.exp (-10))
    (hE_ge : 20 ≤ c_DH / (48000 * θ₁))
    (hC_aHv : 1 ≤ C_aHv)
    (haHv : ∀ N P η : ℝ, 1 < N → 1 ≤ P → P ≤ N ^ (2773 / 10000 : ℝ) → 0 ≤ η →
      ∀ S W : Finset (OAI.Ostmann.PrimitiveComplexCharacter × ℂ),
        (∀ i ∈ S, (i.1.modulus : ℝ) ≤ P) → (∀ i ∈ S, 1 + |i.2.im| ≤ N ^ (10 : ℝ)) →
        (∀ i ∈ S, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1 - η / Real.log N) → (∀ i ∈ S, i.1.L i.2 = 0) →
        (∀ j ∈ W, (j.1.modulus : ℝ) ≤ P) → (∀ j ∈ W, 1 + |j.2.im| ≤ N ^ (10 : ℝ)) →
        (∀ j ∈ W, 1 / 2 ≤ j.2.re ∧ j.2.re ≤ 1) → (∀ j ∈ W, j.1.L j.2 = 0) →
        (∑ i ∈ S, ∑ j ∈ W, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P i * aY.iw.g8 N P j) ≤
          C_aHv * Real.exp (-η / 1000))
    (hC_aAW : 0 < C_aAW)
    (haAW : ∀ N P η : ℝ, 1 < N → 1 ≤ P → P ≤ N ^ (2773 / 10000 : ℝ) → 0 ≤ η →
      ∀ S : Finset (OAI.Ostmann.PrimitiveComplexCharacter × ℂ),
        (∀ i ∈ S, (i.1.modulus : ℝ) ≤ P) → (∀ i ∈ S, 1 + |i.2.im| ≤ N ^ (10 : ℝ)) →
        (∀ i ∈ S, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1 - η / Real.log N) → (∀ i ∈ S, i.1.L i.2 = 0) →
        (∑ i ∈ S, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P i) ≤
          C_aAW * Real.exp (-η / 1000))
    (hδB : 0 < δ_B)
    (hδ_hi : (Real.sqrt C_aHv + 1) * Real.exp (-10 * (c_DH / (48000 * θ₁))) ≤ δ_B / 4)
    (hδ_lo : (C_aAW + C_aHv + 1) * Real.exp η₀ * Real.exp (-10 * (c_DH / (24000 * θ₁))) ≤ δ_B / 4) :
    ∃ N_B0 : ℕ, 1000 ≤ N_B0 ∧ ∀ N : ℕ, N_B0 ≤ N →
      ∀ (χ₁ : OAI.Ostmann.PrimitiveComplexCharacter) (β₁ : ℝ),
        χ₁.modulus ≤ ⌊(N : ℝ) ^ θ₁⌋₊ → χ₁.character ^ 2 = 1 →
        1 - η₀ / Real.log (N : ℝ) < β₁ → β₁ < 1 → χ₁.L (β₁ : ℂ) = 0 →
        analyticOrderNatAt χ₁.L (β₁ : ℂ) = 1 →
        let P₂ := ⌊(N : ℝ) ^ (4 * θ₁)⌋₊
        let lamStar := min 1 ((1 - β₁) * Real.log (N : ℝ))
        f7_erase N P₂ χ₁ β₁ ≤ δ_B * lamStar ^ 2 ∧
        (∑ ψ ∈ (aY.jR.sK P₂).erase χ₁,
            (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₂ ψ) ≤ δ_B * lamStar ^ 2 ∧
        (∑ ψ ∈ (aY.jR.sK P₂).erase χ₁,
            aY.iw.bY χ₁.modulus ψ.modulus * aY.iw.f7 N P₂ ψ) ≤ δ_B * lamStar ^ 2 ∧
        (∑ χ ∈ (aY.jR.sK P₂).erase χ₁, ∑ ψ ∈ (aY.jR.sK P₂).erase χ₁,
            aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ * aY.iw.f7 N P₂ ψ) ≤
          δ_B * lamStar ^ 2 := by
  obtain ⟨C_hi, hC_hi, hhi⟩ := high_zeros_bound
  obtain ⟨c_S0, hcS0, hsiegel⟩ := siegel_beta_lower_eps (θ₁ / 2) (by linarith) (by linarith)
  have hθ_sq1 : θ₁ ^ 2 < 1 / 16000 := by nlinarith
  have hθ_sq2 : θ₁ ^ 2 < 12 * θ₁ := by nlinarith
  have h_log_atTop : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N_log, hN_log⟩ := Filter.eventually_atTop.1 (h_log_atTop.eventually_ge_atTop (max 2 (4 * η₀)))
  have h_P2_atTop : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (4 * θ₁)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N_P2, hN_P2⟩ := Filter.eventually_atTop.1 (h_P2_atTop.eventually_ge_atTop 6)
  let c_min : ℝ := min 1 (c_S0 ^ 2)
  have hc_min : 0 < c_min := lt_min zero_lt_one (sq_pos_of_pos hcS0)
  let K_exp : ℝ := Real.sqrt C_aHv + C_aAW + C_aHv * Real.exp η₀ + 1
  have hK_exp : 0 < K_exp := by positivity
  have h_16k : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 16000 - θ₁ ^ 2))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith [hθ_sq1] : 0 < 1 / 16000 - θ₁ ^ 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N_16k, hN_16k⟩ := Filter.eventually_atTop.1
    (h_16k.eventually_le_const (by positivity : 0 < (δ_B / (4 * K_exp)) * c_min))
  let K_hi : ℝ := 128 * (Real.sqrt C_hi + C_hi * Real.exp η₀ + C_hi + 1)
  have hK_hi : 0 < K_hi := by positivity
  have h_12th : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(12 * θ₁ - θ₁ ^ 2))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith [hθ_sq2] : 0 < 12 * θ₁ - θ₁ ^ 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N_12th, hN_12th⟩ := Filter.eventually_atTop.1
    (h_12th.eventually_le_const (by positivity : 0 < (δ_B / K_hi) * c_min))
  let N_B0 : ℕ := max (max 1000 N_log) (max N_P2 (max N_16k N_12th))
  refine ⟨N_B0, by omega, ?_⟩
  intro N hN χ₁ β₁ hq₁ hsq₁ hβ_lo hβ_hi hzβ hordβ
  have hN2 : 2 ≤ N := by omega
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hlog_bd : max 2 (4 * η₀) ≤ Real.log (N : ℝ) := hN_log N (by omega)
  have hlog2 : 2 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlog_bd
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hβ_half : 1 / 2 ≤ β₁ := by
    have h4η : 4 * η₀ ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hlog_bd
    have : η₀ / Real.log (N : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hlog_pos (by norm_num)]
      linarith
    linarith
  let P₁ := ⌊(N : ℝ) ^ θ₁⌋₊
  let P₂ := ⌊(N : ℝ) ^ (4 * θ₁)⌋₊
  let lamN : ℝ := (1 - β₁) * Real.log (N : ℝ)
  let lamStar : ℝ := min 1 lamN
  have hlam_pos : 0 < lamN := mul_pos (by linarith) hlog_pos
  have hlams_pos : 0 < lamStar := lt_min zero_lt_one hlam_pos
  have hlams_le1 : lamStar ≤ 1 := min_le_left _ _
  have hlam_lt_η0 : lamN < η₀ := by
    dsimp [lamN]
    rw [sub_lt_comm, lt_div_iff₀ hlog_pos] at hβ_lo
    linarith
  have hP2_rpow6 : (6 : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) := hN_P2 N (by omega)
  have hP2_lt : (N : ℝ) ^ (4 * θ₁) < (P₂ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hP2_ge1_nat : 1 ≤ P₂ := by
    by_contra! h0
    have hz : P₂ = 0 := Nat.lt_one_iff.mp h0
    rw [hz, Nat.cast_zero, zero_add] at hP2_lt
    linarith
  have hP2_ge1 : (1 : ℝ) ≤ P₂ := by exact_mod_cast hP2_ge1_nat
  have hP2_pos : (0 : ℝ) < P₂ := by positivity
  have hP2_le : (P₂ : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) := Nat.floor_le (by positivity)
  have hP2_half : (N : ℝ) ^ (4 * θ₁) / 2 ≤ P₂ := by linarith
  have hP2_2773 : (P₂ : ℝ) ≤ (N : ℝ) ^ (2773 / 10000 : ℝ) :=
    hP2_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hP2_4_le : (P₂ : ℝ) ^ 4 ≤ (N : ℝ) ^ (16 * θ₁) := by
    calc
      (P₂ : ℝ) ^ 4 ≤ ((N : ℝ) ^ (4 * θ₁)) ^ 4 := pow_le_pow_left₀ hP2_pos.le hP2_le 4
      _ = (N : ℝ) ^ (16 * θ₁) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; ring
  have hP2_4_ge1 : 1 ≤ (P₂ : ℝ) ^ 4 := one_le_pow₀ hP2_ge1
  have hP2_4_2773 : (P₂ : ℝ) ^ 4 ≤ (N : ℝ) ^ (2773 / 10000 : ℝ) :=
    hP2_4_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hP1_le_P2 : P₁ ≤ P₂ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hq1_le_P2 : (χ₁.modulus : ℝ) ≤ P₂ := by exact_mod_cast hq₁.trans hP1_le_P2
  have hq1_le_N : (χ₁.modulus : ℝ) ≤ (N : ℝ) ^ θ₁ :=
    (by exact_mod_cast hq₁ : (χ₁.modulus : ℝ) ≤ P₁).trans (Nat.floor_le (by positivity))
  -- Lower bound `lamStar^2 ≥ c_min * N^(-θ₁^2)`:
  have hlams_sq_min : c_min * (N : ℝ) ^ (-(θ₁ ^ 2)) ≤ lamStar ^ 2 := by
    by_cases hl1 : 1 ≤ lamN
    · have hl_eq : lamStar = 1 := min_eq_left hl1
      rw [hl_eq, one_pow]
      have hmin1 : c_min ≤ 1 := min_le_left _ _
      have hN_le1 : (N : ℝ) ^ (-(θ₁ ^ 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr (sq_nonneg _))
      nlinarith [Real.rpow_nonneg hN0.le (-(θ₁ ^ 2))]
    · push Not at hl1
      have hl_eq : lamStar = lamN := min_eq_right hl1.le
      rw [hl_eq]
      letI : NeZero χ₁.modulus := ⟨χ₁.positive.ne'⟩
      have hsieg := hsiegel χ₁.modulus χ₁.character χ₁.primitive χ₁.nontrivial hsq₁ β₁ hβ_hi hzβ
      have h1β : c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) ≤ 1 - β₁ := by
        refine le_trans ?_ hsieg
        apply mul_le_mul_of_nonneg_left _ hcS0.le
        calc
          (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) = ((N : ℝ) ^ θ₁) ^ (-(θ₁ / 2)) := by
            rw [← Real.rpow_mul hN0.le]; congr 1; ring
          _ ≤ (χ₁.modulus : ℝ) ^ (-(θ₁ / 2)) :=
            Real.rpow_le_rpow_of_nonpos (by exact_mod_cast χ₁.positive) hq1_le_N (by linarith)
      have hlam_lo : c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) ≤ lamN := by
        dsimp [lamN]
        calc
          c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) ≤ (1 - β₁) * 1 := (mul_one (1 - β₁)).symm ▸ h1β
          _ ≤ (1 - β₁) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hsq' : (c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2))) ^ (2 : ℕ) ≤ lamN ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hlam_lo 2
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(θ₁ ^ 2 / 2))) 2, ← Real.rpow_mul hN0.le] at hsq'
      have hpow_eq : (-(θ₁ ^ 2 / 2)) * ((2 : ℕ) : ℝ) = -(θ₁ ^ 2) := by push_cast; ring
      rw [hpow_eq] at hsq'
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hN0.le _)) hsq'
  have h_crush_16k : ∀ K : ℝ, 0 ≤ K → K ≤ K_exp →
      K * (N : ℝ) ^ (-(1 / 16000 : ℝ)) ≤ (δ_B / 4) * lamStar ^ 2 := by
    intro K hK0 hKK
    have hbd := hN_16k N (by omega)
    have hsp : (N : ℝ) ^ (-(1 / 16000 : ℝ)) = (N : ℝ) ^ (-(1 / 16000 - θ₁ ^ 2)) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hK_bd : K * (N : ℝ) ^ (-(1 / 16000 - θ₁ ^ 2)) ≤ (δ_B / 4) * c_min := by
      calc
        K * (N : ℝ) ^ (-(1 / 16000 - θ₁ ^ 2))
            ≤ K_exp * ((δ_B / (4 * K_exp)) * c_min) := mul_le_mul hKK hbd (Real.rpow_nonneg hN0.le _) hK_exp.le
        _ = (δ_B / 4) * c_min := by field_simp [hK_exp.ne']
    calc
      K * (N : ℝ) ^ (-(1 / 16000 : ℝ))
          = (K * (N : ℝ) ^ (-(1 / 16000 - θ₁ ^ 2))) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by rw [hsp]; ring
      _ ≤ ((δ_B / 4) * c_min) * (N : ℝ) ^ (-(θ₁ ^ 2)) :=
            mul_le_mul_of_nonneg_right hK_bd (Real.rpow_nonneg hN0.le _)
      _ = (δ_B / 4) * (c_min * (N : ℝ) ^ (-(θ₁ ^ 2))) := by ring
      _ ≤ (δ_B / 4) * lamStar ^ 2 := mul_le_mul_of_nonneg_left hlams_sq_min (by positivity)
  have h_crush_12th : ∀ K : ℝ, 0 ≤ K → 4 * K ≤ K_hi →
      K * (N : ℝ) ^ (-(12 * θ₁)) ≤ (δ_B / 4) * lamStar ^ 2 := by
    intro K hK0 hKK
    have hbd := hN_12th N (by omega)
    have hsp : (N : ℝ) ^ (-(12 * θ₁)) = (N : ℝ) ^ (-(12 * θ₁ - θ₁ ^ 2)) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hK_bd : K * (N : ℝ) ^ (-(12 * θ₁ - θ₁ ^ 2)) ≤ (δ_B / 4) * c_min := by
      calc
        K * (N : ℝ) ^ (-(12 * θ₁ - θ₁ ^ 2))
            ≤ (K_hi / 4) * ((δ_B / K_hi) * c_min) :=
              mul_le_mul (by linarith) hbd (Real.rpow_nonneg hN0.le _) (by positivity)
        _ = (δ_B / 4) * c_min := by field_simp [hK_hi.ne']
    calc
      K * (N : ℝ) ^ (-(12 * θ₁))
          = (K * (N : ℝ) ^ (-(12 * θ₁ - θ₁ ^ 2))) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by rw [hsp]; ring
      _ ≤ ((δ_B / 4) * c_min) * (N : ℝ) ^ (-(θ₁ ^ 2)) :=
            mul_le_mul_of_nonneg_right hK_bd (Real.rpow_nonneg hN0.le _)
      _ = (δ_B / 4) * (c_min * (N : ℝ) ^ (-(θ₁ ^ 2))) := by ring
      _ ≤ (δ_B / 4) * lamStar ^ 2 := mul_le_mul_of_nonneg_left hlams_sq_min (by positivity)
  -- Key Deuring-Heilbronn parameter η_DH:
  let ratio : ℝ := c'_DH / (24 * θ₁ * lamN)
  have hratio_ge : Real.exp 10 ≤ ratio := by
    dsimp [ratio]
    rw [le_div_iff₀ (by positivity)]
    calc
      Real.exp 10 * (24 * θ₁ * lamN) ≤ Real.exp 10 * (24 * θ₁ * η₀) := by gcongr
      _ ≤ Real.exp 10 * (c'_DH * Real.exp (-10)) := by gcongr
      _ = c'_DH * (Real.exp 10 * Real.exp (-10)) := by ring
      _ = c'_DH := by rw [← Real.exp_add]; simp
  have hratio_inv : ratio⁻¹ ≤ Real.exp (-10) * lamStar := by
    have hr_pos : 0 < ratio := lt_of_lt_of_le (Real.exp_pos 10) hratio_ge
    have hinv_eq : ratio⁻¹ = 24 * θ₁ * lamN / c'_DH := by dsimp [ratio]; rw [inv_div]
    rw [hinv_eq, div_le_iff₀ hcDH']
    by_cases hl1 : lamN ≤ 1
    · have hl_eq : lamStar = lamN := min_eq_right hl1
      rw [hl_eq]
      have h1 : 24 * θ₁ ≤ c'_DH * Real.exp (-10) := le_trans (le_mul_of_one_le_right (by positivity) hη0) hθ_exp
      nlinarith [mul_le_mul_of_nonneg_right h1 hlam_pos.le]
    · push Not at hl1
      have hl_eq : lamStar = 1 := min_eq_left hl1.le
      rw [hl_eq, mul_one]
      have h1 : 24 * θ₁ * lamN ≤ c'_DH * Real.exp (-10) := (mul_le_mul_of_nonneg_left hlam_lt_η0.le (by positivity)).trans hθ_exp
      linarith
  have hlog_ratio_ge : 10 ≤ Real.log ratio := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hratio_ge
  let η_DH : ℝ := min ((Real.log (N : ℝ)) / 8) ((c_DH / (24 * θ₁)) * Real.log ratio)
  have hη_DH0 : 0 ≤ η_DH := le_min (by positivity) (by positivity)
  have hdh_repel : ∀ (χ₂ : OAI.Ostmann.PrimitiveComplexCharacter) (ρ₀ : ℂ),
      (χ₂.modulus : ℝ) ≤ P₂ → 0 < ρ₀.re → |ρ₀.im| ≤ (P₂ : ℝ) ^ 4 →
      χ₂.L ρ₀ = 0 → ¬(χ₂ = χ₁ ∧ ρ₀ = (β₁ : ℂ)) →
      ρ₀.re ≤ 1 - η_DH / Real.log (N : ℝ) := by
    intro χ₂ ρ₀ hq₂ hρ0_pos him₂ hz₂ hne
    have hT0 : 0 ≤ (P₂ : ℝ) ^ 4 := by positivity
    have hdh := hDH2 χ₁ χ₂ β₁ ρ₀ ((P₂ : ℝ) ^ 4) hsq₁ hβ_hi hzβ hρ0_pos hz₂ hne hT0 him₂
    let L_max := Goldbach.logHeight (max χ₁.modulus χ₂.modulus) ((P₂ : ℝ) ^ 4)
    have hL1 : 1 ≤ L_max := by
      have hm_ge1 : (1 : ℝ) ≤ ((max χ₁.modulus χ₂.modulus : ℕ) : ℝ) := by
        exact_mod_cast le_max_of_le_left χ₁.positive
      have harg4 : (4 : ℝ) ≤ 2 * ((max χ₁.modulus χ₂.modulus : ℕ) : ℝ) * (2 + |(P₂ : ℝ) ^ 4|) := by
        nlinarith [abs_nonneg ((P₂ : ℝ) ^ 4)]
      have hexp4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      simpa only [L_max, Goldbach.logHeight, Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (hexp4.trans harg4)
    have hL0 : 0 < L_max := zero_lt_one.trans_le hL1
    have hL_le : L_max ≤ 24 * θ₁ * Real.log (N : ℝ) := by
      have hmax_le : ((max χ₁.modulus χ₂.modulus : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) := by
        have hnat : max χ₁.modulus χ₂.modulus ≤ P₂ := max_le (hq₁.trans hP1_le_P2) (by exact_mod_cast hq₂)
        exact (by exact_mod_cast hnat : ((max χ₁.modulus χ₂.modulus : ℕ) : ℝ) ≤ P₂).trans hP2_le
      have h2T : 2 + |(P₂ : ℝ) ^ 4| ≤ 3 * (N : ℝ) ^ (16 * θ₁) := by
        rw [abs_of_nonneg hT0]
        have h1N : (1 : ℝ) ≤ (N : ℝ) ^ (16 * θ₁) := Real.one_le_rpow hN1 (by positivity)
        linarith [hP2_4_le]
      have harg : 2 * ((max χ₁.modulus χ₂.modulus : ℕ) : ℝ) * (2 + |(P₂ : ℝ) ^ 4|) ≤ (N : ℝ) ^ (24 * θ₁) := by
        calc
          2 * ((max χ₁.modulus χ₂.modulus : ℕ) : ℝ) * (2 + |(P₂ : ℝ) ^ 4|)
              ≤ 2 * (N : ℝ) ^ (4 * θ₁) * (3 * (N : ℝ) ^ (16 * θ₁)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by norm_num)) h2T (by positivity) (by positivity)
          _ = 6 * (N : ℝ) ^ (20 * θ₁) := by
                calc
                  2 * (N : ℝ) ^ (4 * θ₁) * (3 * (N : ℝ) ^ (16 * θ₁))
                      = 6 * ((N : ℝ) ^ (4 * θ₁) * (N : ℝ) ^ (16 * θ₁)) := by ring
                  _ = 6 * (N : ℝ) ^ (20 * θ₁) := by
                      rw [← Real.rpow_add hN0]; congr 2; ring
          _ ≤ (N : ℝ) ^ (4 * θ₁) * (N : ℝ) ^ (20 * θ₁) :=
                mul_le_mul_of_nonneg_right hP2_rpow6 (by positivity)
          _ = (N : ℝ) ^ (24 * θ₁) := by rw [← Real.rpow_add hN0]; congr 1; ring
      have hm_pos : (0 : ℝ) < (max χ₁.modulus χ₂.modulus : ℕ) := by
        exact_mod_cast lt_of_lt_of_le χ₁.positive (le_max_left _ _)
      have hlg := Real.log_le_log (by positivity : 0 < 2 * ((max χ₁.modulus χ₂.modulus : ℕ) : ℝ) * (2 + |(P₂ : ℝ) ^ 4|)) harg
      simpa only [L_max, Goldbach.logHeight, Real.log_rpow hN0] using hlg
    have hrat_le : ratio ≤ c'_DH / ((1 - β₁) * L_max) := by
      dsimp [ratio]
      apply div_le_div_of_nonneg_left hcDH'.le (by positivity)
      calc
        (1 - β₁) * L_max ≤ (1 - β₁) * (24 * θ₁ * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_le (by linarith)
        _ = 24 * θ₁ * lamN := by dsimp [lamN]; ring
    have hlog_le : Real.log ratio ≤ Real.log (c'_DH / ((1 - β₁) * L_max)) :=
      Real.log_le_log (by positivity) hrat_le
    have hcoef_le : c_DH / (24 * θ₁ * Real.log (N : ℝ)) ≤ c_DH / L_max :=
      div_le_div_of_nonneg_left hcDH.le hL0 hL_le
    have hmul_le : c_DH / (24 * θ₁ * Real.log (N : ℝ)) * Real.log ratio ≤
        c_DH / L_max * Real.log (c'_DH / ((1 - β₁) * L_max)) :=
      mul_le_mul hcoef_le hlog_le (by linarith) (by positivity)
    have hdiv_le : η_DH / Real.log (N : ℝ) ≤
        min (1 / 8 : ℝ) (c_DH / L_max * Real.log (c'_DH / ((1 - β₁) * L_max))) := by
      by_cases h18 : (Real.log (N : ℝ)) / 8 ≤ (c_DH / (24 * θ₁)) * Real.log ratio
      · have heq : η_DH = (Real.log (N : ℝ)) / 8 := min_eq_left h18
        rw [heq, div_div_cancel_left' hlog_pos.ne']
        refine le_min (by norm_num) ?_
        calc
          (8 : ℝ)⁻¹ = ((Real.log (N : ℝ)) / 8) / Real.log (N : ℝ) := by field_simp [hlog_pos.ne']
          _ ≤ ((c_DH / (24 * θ₁)) * Real.log ratio) / Real.log (N : ℝ) :=
              div_le_div_of_nonneg_right h18 hlog_pos.le
          _ = c_DH / (24 * θ₁ * Real.log (N : ℝ)) * Real.log ratio := by ring
          _ ≤ c_DH / L_max * Real.log (c'_DH / ((1 - β₁) * L_max)) := hmul_le
      · push Not at h18
        have heq : η_DH = (c_DH / (24 * θ₁)) * Real.log ratio := min_eq_right h18.le
        rw [heq]
        refine le_min ?_ ((le_of_eq (by ring)).trans hmul_le)
        calc
          ((c_DH / (24 * θ₁)) * Real.log ratio) / Real.log (N : ℝ)
              ≤ ((Real.log (N : ℝ)) / 8) / Real.log (N : ℝ) := div_le_div_of_nonneg_right h18.le hlog_pos.le
          _ = 1 / 8 := by field_simp [hlog_pos.ne']
    linarith [hdiv_le.trans hdh]
  -- Bounds for `exp (-η_DH / 1000)` and `exp (-η_DH / 2000)`:
  let E' : ℝ := c_DH / (48000 * θ₁)
  let E : ℝ := c_DH / (24000 * θ₁)
  have hE_eq : E = 2 * E' := by dsimp [E, E']; ring
  have hE'_ge2 : 2 ≤ E' := by dsimp [E'] at *; linarith
  have hE_ge2 : 2 ≤ E := by linarith
  have hexp_1000 : Real.exp (-η_DH / 1000) ≤
      (N : ℝ) ^ (-(1 / 16000 : ℝ)) + Real.exp (-10 * E) * lamStar ^ 2 := by
    by_cases h18 : (Real.log (N : ℝ)) / 8 ≤ (c_DH / (24 * θ₁)) * Real.log ratio
    · have heq : η_DH = (Real.log (N : ℝ)) / 8 := min_eq_left h18
      rw [heq]
      have h1 : Real.exp (-(Real.log (N : ℝ) / 8) / 1000) = (N : ℝ) ^ (-(1 / 8000 : ℝ)) := by
        rw [Real.rpow_def_of_pos hN0]; congr 1; ring
      have h2 : (N : ℝ) ^ (-(1 / 8000 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 16000 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have h3 : 0 ≤ Real.exp (-10 * E) * lamStar ^ 2 := by positivity
      linarith
    · push Not at h18
      have heq : η_DH = (c_DH / (24 * θ₁)) * Real.log ratio := min_eq_right h18.le
      rw [heq]
      have h1 : Real.exp (-((c_DH / (24 * θ₁)) * Real.log ratio) / 1000) = (ratio⁻¹) ^ E := by
        have hr_pos : 0 < ratio := lt_of_lt_of_le (Real.exp_pos 10) hratio_ge
        rw [Real.rpow_def_of_pos (inv_pos.mpr hr_pos), Real.log_inv]
        congr 1; dsimp [E]; ring
      have h2 : (ratio⁻¹) ^ E ≤ (Real.exp (-10) * lamStar) ^ E :=
        Real.rpow_le_rpow (inv_nonneg.mpr (lt_of_lt_of_le (Real.exp_pos 10) hratio_ge).le) hratio_inv (by linarith)
      have h3 : (Real.exp (-10) * lamStar) ^ E = Real.exp (-10 * E) * lamStar ^ E := by
        rw [Real.mul_rpow (Real.exp_pos (-10)).le hlams_pos.le, ← Real.exp_mul]
      have h4 : lamStar ^ E ≤ lamStar ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hlams_pos hlams_le1 hE_ge2
      rw [Real.rpow_two] at h4
      have h5 : Real.exp (-10 * E) * lamStar ^ E ≤ Real.exp (-10 * E) * lamStar ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      linarith [Real.rpow_nonneg hN0.le (-(1 / 16000 : ℝ))]
  have hexp_2000 : Real.exp (-η_DH / 2000) ≤
      (N : ℝ) ^ (-(1 / 16000 : ℝ)) + Real.exp (-10 * E') * lamStar ^ 2 := by
    by_cases h18 : (Real.log (N : ℝ)) / 8 ≤ (c_DH / (24 * θ₁)) * Real.log ratio
    · have heq : η_DH = (Real.log (N : ℝ)) / 8 := min_eq_left h18
      rw [heq]
      have h1 : Real.exp (-(Real.log (N : ℝ) / 8) / 2000) = (N : ℝ) ^ (-(1 / 16000 : ℝ)) := by
        rw [Real.rpow_def_of_pos hN0]; congr 1; ring
      have h3 : 0 ≤ Real.exp (-10 * E') * lamStar ^ 2 := by positivity
      linarith
    · push Not at h18
      have heq : η_DH = (c_DH / (24 * θ₁)) * Real.log ratio := min_eq_right h18.le
      rw [heq]
      have h1 : Real.exp (-((c_DH / (24 * θ₁)) * Real.log ratio) / 2000) = (ratio⁻¹) ^ E' := by
        have hr_pos : 0 < ratio := lt_of_lt_of_le (Real.exp_pos 10) hratio_ge
        rw [Real.rpow_def_of_pos (inv_pos.mpr hr_pos), Real.log_inv]
        congr 1; dsimp [E']; ring
      have h2 : (ratio⁻¹) ^ E' ≤ (Real.exp (-10) * lamStar) ^ E' :=
        Real.rpow_le_rpow (inv_nonneg.mpr (lt_of_lt_of_le (Real.exp_pos 10) hratio_ge).le) hratio_inv (by linarith)
      have h3 : (Real.exp (-10) * lamStar) ^ E' = Real.exp (-10 * E') * lamStar ^ E' := by
        rw [Real.mul_rpow (Real.exp_pos (-10)).le hlams_pos.le, ← Real.exp_mul]
      have h4 : lamStar ^ E' ≤ lamStar ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hlams_pos hlams_le1 hE'_ge2
      rw [Real.rpow_two] at h4
      have h5 : Real.exp (-10 * E') * lamStar ^ E' ≤ Real.exp (-10 * E') * lamStar ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      linarith [Real.rpow_nonneg hN0.le (-(1 / 16000 : ℝ))]
  have hrat_P2 : (P₂ : ℝ) / (P₂ : ℝ) ^ 4 ≤ 8 * (N : ℝ) ^ (-(12 * θ₁)) := by
    have heq : (P₂ : ℝ) / (P₂ : ℝ) ^ 4 = (P₂ : ℝ) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hP2_pos.le, Real.rpow_natCast]
      field_simp [hP2_pos.ne']
    rw [heq]
    calc
      (P₂ : ℝ) ^ (-3 : ℝ) ≤ ((N : ℝ) ^ (4 * θ₁) / 2) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hP2_half (by norm_num)
      _ = 8 * (N : ℝ) ^ (-(12 * θ₁)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hN0.le, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num; ring
  have hrat_P2_sq : ((P₂ : ℝ) / (P₂ : ℝ) ^ 4) ^ 2 ≤ 8 * (N : ℝ) ^ (-(12 * θ₁)) := by
    have h0 : 0 ≤ (P₂ : ℝ) / (P₂ : ℝ) ^ 4 := by positivity
    have h1 : (P₂ : ℝ) / (P₂ : ℝ) ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr (le_self_pow₀ hP2_ge1 (by norm_num))
    exact (by nlinarith : ((P₂ : ℝ) / (P₂ : ℝ) ^ 4) ^ 2 ≤ (P₂ : ℝ) / (P₂ : ℝ) ^ 4).trans hrat_P2
  -- Bound 1: `f7_erase N P₂ χ₁ β₁ ≤ δ_B * lamStar ^ 2`
  have hbound1 : f7_erase N P₂ χ₁ β₁ ≤ δ_B * lamStar ^ 2 := by
    let T_er := (jP.tA χ₁ (1 / 10000) ((N : ℝ) ^ 6)).erase (β₁ : ℂ)
    let S_lo_χ := (T_er.filter (fun ρ => |ρ.im| ≤ (P₂ : ℝ) ^ 4)).image (fun ρ => (χ₁, ρ))
    let S_hi_χ := (T_er.filter (fun ρ => (P₂ : ℝ) ^ 4 < |ρ.im|)).image (fun ρ => (χ₁, ρ))
    have hsplit : f7_erase N P₂ χ₁ β₁ =
        (∑ i ∈ S_lo_χ, aY.iw.g8 N P₂ i) + (∑ i ∈ S_hi_χ, aY.iw.g8 N P₂ i) := by
      unfold f7_erase
      rw [Finset.sum_image (fun ρ _ σ _ he => (Prod.mk.inj he).2),
        Finset.sum_image (fun ρ _ σ _ he => (Prod.mk.inj he).2)]
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ρ _
      by_cases h : |ρ.im| ≤ (P₂ : ℝ) ^ 4 <;> simp [h, not_le.mpr, not_lt.mpr]
    have hSlo_props :
        (∀ i ∈ S_lo_χ, (i.1.modulus : ℝ) ≤ P₂) ∧
        (∀ i ∈ S_lo_χ, 1 + |i.2.im| ≤ (N : ℝ) ^ (10 : ℝ)) ∧
        (∀ i ∈ S_lo_χ, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1 - η_DH / Real.log (N : ℝ)) ∧
        (∀ i ∈ S_lo_χ, i.1.L i.2 = 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi; obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hi; exact hq1_le_P2
      · intro i hi
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hi
        have hxd := jP.XD χ₁ (1 / 10000) ((N : ℝ) ^ 6) ρ (Finset.mem_erase.mp (Finset.mem_filter.mp hρ).1).2
        exact (by linarith [hxd.2.2.1] : 1 + |ρ.im| ≤ (N : ℝ) ^ 6 + 2).trans (aY.iw.aHN hN2r)
      · intro i hi
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hi
        have hfm := Finset.mem_filter.mp hρ
        have hne : ρ ≠ (β₁ : ℂ) := (Finset.mem_erase.mp hfm.1).1
        have hxd := jP.XD χ₁ (1 / 10000) ((N : ℝ) ^ 6) ρ (Finset.mem_erase.mp hfm.1).2
        refine ⟨by linarith [hxd.1], hdh_repel χ₁ ρ hq1_le_P2 (by linarith [hxd.1]) hfm.2 hxd.2.2.2 (fun hc => hne hc.2)⟩
      · intro i hi
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hi
        exact (jP.XD χ₁ (1 / 10000) ((N : ℝ) ^ 6) ρ (Finset.mem_erase.mp (Finset.mem_filter.mp hρ).1).2).2.2.2
    have hShi_props :
        (∀ i ∈ S_hi_χ, (i.1.modulus : ℝ) ≤ P₂) ∧
        (∀ i ∈ S_hi_χ, (P₂ : ℝ) ^ 4 ≤ 1 + |i.2.im|) ∧
        (∀ i ∈ S_hi_χ, 1 + |i.2.im| ≤ (N : ℝ) ^ (10 : ℝ)) ∧
        (∀ i ∈ S_hi_χ, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1) ∧
        (∀ i ∈ S_hi_χ, i.1.L i.2 = 0) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hi; exact hq1_le_P2
      · intro i hi; obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hi; linarith [(Finset.mem_filter.mp hρ).2]
      · intro i hi
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hi
        have hxd := jP.XD χ₁ (1 / 10000) ((N : ℝ) ^ 6) ρ (Finset.mem_erase.mp (Finset.mem_filter.mp hρ).1).2
        exact (by linarith [hxd.2.2.1] : 1 + |ρ.im| ≤ (N : ℝ) ^ 6 + 2).trans (aY.iw.aHN hN2r)
      · intro i hi
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hi
        have hxd := jP.XD χ₁ (1 / 10000) ((N : ℝ) ^ 6) ρ (Finset.mem_erase.mp (Finset.mem_filter.mp hρ).1).2
        exact ⟨by linarith [hxd.1], hxd.2.1⟩
      · intro i hi
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hi
        exact (jP.XD χ₁ (1 / 10000) ((N : ℝ) ^ 6) ρ (Finset.mem_erase.mp (Finset.mem_filter.mp hρ).1).2).2.2.2
    have hlo_sq : (∑ i ∈ S_lo_χ, aY.iw.g8 N P₂ i) ^ 2 ≤ C_aHv * Real.exp (-η_DH / 1000) := by
      have ha := haHv N P₂ η_DH (by linarith) hP2_ge1 hP2_2773 hη_DH0 S_lo_χ S_lo_χ
        hSlo_props.1 hSlo_props.2.1 hSlo_props.2.2.1 hSlo_props.2.2.2
        hSlo_props.1 hSlo_props.2.1
        (fun i hi => ⟨(hSlo_props.2.2.1 i hi).1, (hSlo_props.2.2.1 i hi).2.trans (by linarith [show 0 ≤ η_DH / Real.log (N : ℝ) by positivity])⟩)
        hSlo_props.2.2.2
      have hsq_eq : (∑ i ∈ S_lo_χ, aY.iw.g8 N P₂ i) ^ 2 =
          ∑ i ∈ S_lo_χ, ∑ j ∈ S_lo_χ, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j := by
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j hj
        obtain ⟨ρ₁, _, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨ρ₂, _, rfl⟩ := Finset.mem_image.mp hj
        rw [bY_self_eq_one χ₁.modulus χ₁.positive, one_mul]
      exact hsq_eq.symm ▸ ha
    have hlo_sum : (∑ i ∈ S_lo_χ, aY.iw.g8 N P₂ i) ≤ Real.sqrt C_aHv * Real.exp (-η_DH / 2000) := by
      have hnn : 0 ≤ ∑ i ∈ S_lo_χ, aY.iw.g8 N P₂ i := Finset.sum_nonneg (fun _ _ => aY.iw.Gp hN0.le hP2_pos.le _)
      have hsqrt := Real.sqrt_le_sqrt hlo_sq
      have hexp2 : Real.exp (-η_DH / 1000) = Real.exp (-η_DH / 2000) ^ 2 := by
        rw [pow_two, ← Real.exp_add]; congr 1; ring
      rw [Real.sqrt_sq hnn, Real.sqrt_mul (by linarith), hexp2, Real.sqrt_sq (Real.exp_pos _).le] at hsqrt
      exact hsqrt
    have hhi_self := hhi N P₂ ((P₂ : ℝ) ^ 4) (by linarith only [hN2r]) hP2_ge1 (le_self_pow₀ hP2_ge1 (by norm_num)) hP2_4_2773
      S_hi_χ S_hi_χ hShi_props.1 hShi_props.2.1 hShi_props.2.2.1 hShi_props.2.2.2.1 hShi_props.2.2.2.2
      hShi_props.1 hShi_props.2.2.1 hShi_props.2.2.2.1 hShi_props.2.2.2.2
    have hhi_sum : (∑ i ∈ S_hi_χ, aY.iw.g8 N P₂ i) ≤ 8 * Real.sqrt C_hi * (N : ℝ) ^ (-(12 * θ₁)) := by
      have hsq : (∑ i ∈ S_hi_χ, aY.iw.g8 N P₂ i) ^ 2 ≤ ((P₂ : ℝ) / (P₂ : ℝ) ^ 4) ^ 2 * C_hi := by
        have hsq_eq : (∑ i ∈ S_hi_χ, aY.iw.g8 N P₂ i) ^ 2 =
            ∑ i ∈ S_hi_χ, ∑ j ∈ S_hi_χ, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j := by
          rw [pow_two, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j hj
          obtain ⟨ρ₁, _, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨ρ₂, _, rfl⟩ := Finset.mem_image.mp hj
          rw [bY_self_eq_one χ₁.modulus χ₁.positive, one_mul]
        exact hsq_eq.symm ▸ hhi_self.2.1
      have hnn : 0 ≤ ∑ i ∈ S_hi_χ, aY.iw.g8 N P₂ i := Finset.sum_nonneg (fun _ _ => aY.iw.Gp hN0.le hP2_pos.le _)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hnn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
      exact hsqrt.trans ((mul_le_mul_of_nonneg_right hrat_P2 (Real.sqrt_nonneg _)).trans_eq (by ring))
    have h1_lo : Real.sqrt C_aHv * Real.exp (-η_DH / 2000) ≤ (δ_B / 2) * lamStar ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hexp_2000 (Real.sqrt_nonneg C_aHv)
      have hp_exp : 0 ≤ C_aHv * Real.exp η₀ := by positivity
      have h1 : Real.sqrt C_aHv * (N : ℝ) ^ (-(1 / 16000 : ℝ)) ≤ (δ_B / 4) * lamStar ^ 2 :=
        h_crush_16k (Real.sqrt C_aHv) (Real.sqrt_nonneg _)
          (by dsimp [K_exp]; linarith only [hC_aAW, hp_exp])
      have h2 : Real.sqrt C_aHv * Real.exp (-10 * E') * lamStar ^ 2 ≤ (δ_B / 4) * lamStar ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        calc
          Real.sqrt C_aHv * Real.exp (-10 * E')
              ≤ (Real.sqrt C_aHv + 1) * Real.exp (-10 * E') := by gcongr; linarith
          _ ≤ δ_B / 4 := hδ_hi
      linarith only [hmul, h1, h2]
    have h1_hi : 8 * Real.sqrt C_hi * (N : ℝ) ^ (-(12 * θ₁)) ≤ (δ_B / 4) * lamStar ^ 2 := by
      have hp_exp : 0 ≤ C_hi * Real.exp η₀ := by positivity
      exact h_crush_12th (8 * Real.sqrt C_hi) (by positivity)
        (by dsimp [K_hi]; linarith only [hC_hi, hp_exp, Real.sqrt_nonneg C_hi])
    have hdl : 0 ≤ δ_B * lamStar ^ 2 := by positivity
    linarith only [hsplit, hlo_sum, hhi_sum, h1_lo, h1_hi, hdl]
  -- Bounds 2, 3, 4 on `F_rest := (aY.jR.sK P₂).erase χ₁`:
  let F_rest := (aY.jR.sK P₂).erase χ₁
  let S_rest := aY.iw.rG F_rest N
  let S_lo_r := S_rest.filter (fun i => |i.2.im| ≤ (P₂ : ℝ) ^ 4)
  let S_hi_r := S_rest.filter (fun i => (P₂ : ℝ) ^ 4 < |i.2.im|)
  have hF_mod : ∀ χ ∈ F_rest, (χ.modulus : ℝ) ≤ P₂ := fun χ hχ => by
    exact_mod_cast aY.jR.awb (Finset.mem_erase.mp hχ).2
  have hSlo_r :
      (∀ i ∈ S_lo_r, (i.1.modulus : ℝ) ≤ P₂) ∧
      (∀ i ∈ S_lo_r, 1 + |i.2.im| ≤ (N : ℝ) ^ (10 : ℝ)) ∧
      (∀ i ∈ S_lo_r, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1 - η_DH / Real.log (N : ℝ)) ∧
      (∀ i ∈ S_lo_r, i.1.L i.2 = 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi; exact (aY.iw.oN hN2r hF_mod (Finset.mem_filter.mp hi).1).1
    · intro i hi; exact (aY.iw.oN hN2r hF_mod (Finset.mem_filter.mp hi).1).2.1
    · intro i hi
      have hfm := Finset.mem_filter.mp hi
      have hm := (aY.iw.aDU F_rest N i).mp hfm.1
      have hne_χ : i.1 ≠ χ₁ := (Finset.mem_erase.mp hm.1).1
      have hxd := jP.XD i.1 (1 / 10000) ((N : ℝ) ^ 6) i.2 hm.2
      exact ⟨by linarith [hxd.1], hdh_repel i.1 i.2 (hF_mod i.1 hm.1) (by linarith [hxd.1]) hfm.2 hxd.2.2.2
        (fun hc => hne_χ hc.1)⟩
    · intro i hi; exact (aY.iw.oN hN2r hF_mod (Finset.mem_filter.mp hi).1).2.2.2.2
  have hShi_r :
      (∀ i ∈ S_hi_r, (i.1.modulus : ℝ) ≤ P₂) ∧
      (∀ i ∈ S_hi_r, (P₂ : ℝ) ^ 4 ≤ 1 + |i.2.im|) ∧
      (∀ i ∈ S_hi_r, 1 + |i.2.im| ≤ (N : ℝ) ^ (10 : ℝ)) ∧
      (∀ i ∈ S_hi_r, 1 / 2 ≤ i.2.re ∧ i.2.re ≤ 1) ∧
      (∀ i ∈ S_hi_r, i.1.L i.2 = 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact (aY.iw.oN hN2r hF_mod (Finset.mem_filter.mp hi).1).1
    · intro i hi; linarith [(Finset.mem_filter.mp hi).2]
    · intro i hi; exact (aY.iw.oN hN2r hF_mod (Finset.mem_filter.mp hi).1).2.1
    · intro i hi; exact ⟨(aY.iw.oN hN2r hF_mod (Finset.mem_filter.mp hi).1).2.2.1,
        (aY.iw.oN hN2r hF_mod (Finset.mem_filter.mp hi).1).2.2.2.1⟩
    · intro i hi; exact (aY.iw.oN hN2r hF_mod (Finset.mem_filter.mp hi).1).2.2.2.2
  have hhi_r_lo := hhi N P₂ ((P₂ : ℝ) ^ 4) (by linarith only [hN2r]) hP2_ge1 (le_self_pow₀ hP2_ge1 (by norm_num)) hP2_4_2773
    S_hi_r S_lo_r hShi_r.1 hShi_r.2.1 hShi_r.2.2.1 hShi_r.2.2.2.1 hShi_r.2.2.2.2
    hSlo_r.1 hSlo_r.2.1
    (fun i hi => ⟨(hSlo_r.2.2.1 i hi).1, (hSlo_r.2.2.1 i hi).2.trans (by linarith [show 0 ≤ η_DH / Real.log (N : ℝ) by positivity])⟩)
    hSlo_r.2.2.2
  have hhi_r_self := hhi N P₂ ((P₂ : ℝ) ^ 4) (by linarith only [hN2r]) hP2_ge1 (le_self_pow₀ hP2_ge1 (by norm_num)) hP2_4_2773
    S_hi_r S_hi_r hShi_r.1 hShi_r.2.1 hShi_r.2.2.1 hShi_r.2.2.2.1 hShi_r.2.2.2.2
    hShi_r.1 hShi_r.2.2.1 hShi_r.2.2.2.1 hShi_r.2.2.2.2
  -- Bound 2: `∑ ψ ∈ F_rest, ψ.modulus^(1/1000000 - 1) * f7 N P₂ ψ ≤ δ_B * lamStar ^ 2`
  have hbound2 : (∑ ψ ∈ F_rest, (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₂ ψ) ≤ δ_B * lamStar ^ 2 := by
    have heq : (∑ ψ ∈ F_rest, (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₂ ψ) =
        ∑ i ∈ S_rest, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₂ i := by
      symm
      convert aY.iw.N9 F_rest (N : ℝ)
        (fun i => (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₂ i) using 1
      apply Finset.sum_congr rfl; intro ψ _; rw [aY.iw.f7, Finset.mul_sum]
    have hsplit : (∑ i ∈ S_rest, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₂ i) =
        (∑ i ∈ S_lo_r, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₂ i) +
        (∑ i ∈ S_hi_r, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₂ i) := by
      simp only [S_lo_r, S_hi_r, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : |i.2.im| ≤ (P₂ : ℝ) ^ 4 <;> simp [h, not_le.mpr, not_lt.mpr]
    have hlo := haAW N P₂ η_DH (by linarith) hP2_ge1 hP2_2773 hη_DH0 S_lo_r
      hSlo_r.1 hSlo_r.2.1 hSlo_r.2.2.1 hSlo_r.2.2.2
    have hhi_w : (∑ i ∈ S_hi_r, (i.1.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.g8 N P₂ i) ≤
        8 * Real.sqrt C_hi * (N : ℝ) ^ (-(12 * θ₁)) :=
      hhi_r_lo.2.2.trans ((mul_le_mul_of_nonneg_right hrat_P2 (Real.sqrt_nonneg _)).trans_eq (by ring))
    have hlo_bd : C_aAW * Real.exp (-η_DH / 1000) ≤ (δ_B / 2) * lamStar ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hexp_1000 hC_aAW.le
      have hp_exp : 0 ≤ C_aHv * Real.exp η₀ := by positivity
      have h1 : C_aAW * (N : ℝ) ^ (-(1 / 16000 : ℝ)) ≤ (δ_B / 4) * lamStar ^ 2 :=
        h_crush_16k C_aAW hC_aAW.le (by dsimp [K_exp]; linarith only [Real.sqrt_nonneg C_aHv, hp_exp])
      have h2 : C_aAW * Real.exp (-10 * E) * lamStar ^ 2 ≤ (δ_B / 4) * lamStar ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h_1exp : 1 ≤ Real.exp η₀ := Real.one_le_exp (by linarith only [hη0])
        have hca : C_aAW ≤ (C_aAW + C_aHv + 1) * Real.exp η₀ := by
          have : C_aAW ≤ C_aAW + C_aHv + 1 := by linarith only [hC_aHv]
          exact this.trans (le_mul_of_one_le_right (by positivity) h_1exp)
        calc
          C_aAW * Real.exp (-10 * E)
              ≤ (C_aAW + C_aHv + 1) * Real.exp η₀ * Real.exp (-10 * E) :=
                mul_le_mul_of_nonneg_right hca (Real.exp_pos _).le
          _ ≤ δ_B / 4 := hδ_lo
      linarith only [hmul, h1, h2]
    have hhi_bd : 8 * Real.sqrt C_hi * (N : ℝ) ^ (-(12 * θ₁)) ≤ (δ_B / 4) * lamStar ^ 2 := by
      have hp_exp : 0 ≤ C_hi * Real.exp η₀ := by positivity
      exact h_crush_12th (8 * Real.sqrt C_hi) (by positivity)
        (by dsimp [K_hi]; linarith only [hC_hi, hp_exp, Real.sqrt_nonneg C_hi])
    have hdl : 0 ≤ δ_B * lamStar ^ 2 := by positivity
    linarith only [heq, hsplit, hlo, hhi_w, hlo_bd, hhi_bd, hdl]
  -- Bound 3: `∑ ψ ∈ F_rest, bY χ₁.modulus ψ.modulus * f7 N P₂ ψ ≤ δ_B * lamStar ^ 2`
  have hbound3 : (∑ ψ ∈ F_rest, aY.iw.bY χ₁.modulus ψ.modulus * aY.iw.f7 N P₂ ψ) ≤ δ_B * lamStar ^ 2 := by
    let W : Finset (OAI.Ostmann.PrimitiveComplexCharacter × ℂ) := {(χ₁, (β₁ : ℂ))}
    have hW_props :
        (∀ j ∈ W, (j.1.modulus : ℝ) ≤ P₂) ∧
        (∀ j ∈ W, 1 + |j.2.im| ≤ (N : ℝ) ^ (10 : ℝ)) ∧
        (∀ j ∈ W, 1 / 2 ≤ j.2.re ∧ j.2.re ≤ 1) ∧
        (∀ j ∈ W, j.1.L j.2 = 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj; rw [Finset.mem_singleton.mp hj]; exact hq1_le_P2
      · intro j hj
        rw [Finset.mem_singleton.mp hj]
        simp only [Complex.ofReal_im, abs_zero, add_zero]
        exact Real.one_le_rpow hN1 (by norm_num)
      · intro j hj
        rw [Finset.mem_singleton.mp hj]
        simp only [Complex.ofReal_re]
        exact ⟨hβ_half, hβ_hi.le⟩
      · intro j hj; rw [Finset.mem_singleton.mp hj]; exact hzβ
    have hg8_lo : Real.exp (-η₀) ≤ aY.iw.g8 N P₂ (χ₁, (β₁ : ℂ)) := by
      have hmult : d7.multiplicity (χ₁, (β₁ : ℂ)) = 1 := by
        change ((analyticOrderNatAt χ₁.L (β₁ : ℂ) : ℕ) : ℝ) = 1
        exact_mod_cast hordβ
      have hiF : aY.iw.iF P₂ (χ₁, (β₁ : ℂ)) = 1 := by
        unfold aY.iw.iF aY.iw.jI
        simp only [Complex.ofReal_im, abs_zero, add_zero, mul_one]
        exact min_eq_left ((one_le_div (by exact_mod_cast χ₁.positive)).mpr hq1_le_P2)
      have hrp : Real.exp (-η₀) ≤ (N : ℝ) ^ ((β₁ : ℂ).re - 1) := by
        simp only [Complex.ofReal_re]
        have heq_exp : Real.exp (-η₀) = (N : ℝ) ^ (-η₀ / Real.log (N : ℝ)) := by
          rw [Real.rpow_def_of_pos hN0]; congr 1; field_simp [hlog_pos.ne']
        rw [heq_exp]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [neg_div]; linarith only [hβ_lo])
      unfold aY.iw.g8
      rw [hmult, one_mul, hiF, one_mul]
      exact hrp
    have heq : (∑ ψ ∈ F_rest, aY.iw.bY χ₁.modulus ψ.modulus * aY.iw.f7 N P₂ ψ) =
        ∑ i ∈ S_rest, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i := by
      symm
      convert aY.iw.N9 F_rest (N : ℝ)
        (fun i => aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i) using 1
      apply Finset.sum_congr rfl; intro ψ _
      rw [aY.iw.aoa, aY.iw.f7, Finset.mul_sum]
    have hsplit : (∑ i ∈ S_rest, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i) =
        (∑ i ∈ S_lo_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i) +
        (∑ i ∈ S_hi_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i) := by
      simp only [S_lo_r, S_hi_r, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : |i.2.im| ≤ (P₂ : ℝ) ^ 4 <;> simp [h, not_le.mpr, not_lt.mpr]
    have hlo_W := haHv N P₂ η_DH (by linarith) hP2_ge1 hP2_2773 hη_DH0 S_lo_r W
      hSlo_r.1 hSlo_r.2.1 hSlo_r.2.2.1 hSlo_r.2.2.2
      hW_props.1 hW_props.2.1 hW_props.2.2.1 hW_props.2.2.2
    have hlo_sum : (∑ i ∈ S_lo_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i) ≤
        C_aHv * Real.exp η₀ * Real.exp (-η_DH / 1000) := by
      have hm : Real.exp (-η₀) * (∑ i ∈ S_lo_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i) ≤
          C_aHv * Real.exp (-η_DH / 1000) := by
        calc
          Real.exp (-η₀) * ∑ i ∈ S_lo_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i
              = ∑ i ∈ S_lo_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i * Real.exp (-η₀) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          _ ≤ ∑ i ∈ S_lo_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i *
                aY.iw.g8 N P₂ (χ₁, (β₁ : ℂ)) := by
                apply Finset.sum_le_sum; intro i _
                exact mul_le_mul_of_nonneg_left hg8_lo (mul_nonneg (aY.iw.s8 _ _) (aY.iw.Gp hN0.le hP2_pos.le _))
          _ = ∑ i ∈ S_lo_r, ∑ j ∈ W, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j := by
                simp only [W, Finset.sum_singleton]
          _ ≤ C_aHv * Real.exp (-η_DH / 1000) := hlo_W
      have hm2 := mul_le_mul_of_nonneg_left hm (Real.exp_pos η₀).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm2
      exact hm2.trans_eq (by ring)
    have hhi_W := (hhi N P₂ ((P₂ : ℝ) ^ 4) (by linarith only [hN2r]) hP2_ge1 (le_self_pow₀ hP2_ge1 (by norm_num)) hP2_4_2773
      S_hi_r W hShi_r.1 hShi_r.2.1 hShi_r.2.2.1 hShi_r.2.2.2.1 hShi_r.2.2.2.2
      hW_props.1 hW_props.2.1 hW_props.2.2.1 hW_props.2.2.2).1
    have hhi_sum : (∑ i ∈ S_hi_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i) ≤
        8 * C_hi * Real.exp η₀ * (N : ℝ) ^ (-(12 * θ₁)) := by
      have hm : Real.exp (-η₀) * (∑ i ∈ S_hi_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i) ≤
          ((P₂ : ℝ) / (P₂ : ℝ) ^ 4) * C_hi := by
        calc
          Real.exp (-η₀) * ∑ i ∈ S_hi_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i
              = ∑ i ∈ S_hi_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i * Real.exp (-η₀) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          _ ≤ ∑ i ∈ S_hi_r, aY.iw.bY i.1.modulus χ₁.modulus * aY.iw.g8 N P₂ i *
                aY.iw.g8 N P₂ (χ₁, (β₁ : ℂ)) := by
                apply Finset.sum_le_sum; intro i _
                exact mul_le_mul_of_nonneg_left hg8_lo (mul_nonneg (aY.iw.s8 _ _) (aY.iw.Gp hN0.le hP2_pos.le _))
          _ = ∑ i ∈ S_hi_r, ∑ j ∈ W, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j := by
                simp only [W, Finset.sum_singleton]
          _ ≤ ((P₂ : ℝ) / (P₂ : ℝ) ^ 4) * C_hi := hhi_W
      have hm2 := mul_le_mul_of_nonneg_left hm (Real.exp_pos η₀).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm2
      exact hm2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrat_P2 (by linarith only [hC_hi]))
        (Real.exp_pos _).le).trans_eq (by ring))
    have hlo_bd : C_aHv * Real.exp η₀ * Real.exp (-η_DH / 1000) ≤ (δ_B / 2) * lamStar ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hexp_1000 (by positivity : 0 ≤ C_aHv * Real.exp η₀)
      have hp_exp : 0 ≤ C_aHv * Real.exp η₀ := by positivity
      have h1 : C_aHv * Real.exp η₀ * (N : ℝ) ^ (-(1 / 16000 : ℝ)) ≤ (δ_B / 4) * lamStar ^ 2 :=
        h_crush_16k (C_aHv * Real.exp η₀) (by positivity)
          (by dsimp [K_exp]; linarith only [Real.sqrt_nonneg C_aHv, hC_aAW, hp_exp])
      have h2 : C_aHv * Real.exp η₀ * Real.exp (-10 * E) * lamStar ^ 2 ≤ (δ_B / 4) * lamStar ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        calc
          C_aHv * Real.exp η₀ * Real.exp (-10 * E)
              ≤ (C_aAW + C_aHv + 1) * Real.exp η₀ * Real.exp (-10 * E) := by
                gcongr; linarith only [hC_aAW]
          _ ≤ δ_B / 4 := hδ_lo
      linarith only [hmul, h1, h2]
    have hhi_bd : 8 * C_hi * Real.exp η₀ * (N : ℝ) ^ (-(12 * θ₁)) ≤ (δ_B / 4) * lamStar ^ 2 := by
      have hp_exp : 0 ≤ C_hi * Real.exp η₀ := by positivity
      exact h_crush_12th (8 * C_hi * Real.exp η₀) (by positivity)
        (by dsimp [K_hi]; linarith only [hC_hi, hp_exp, Real.sqrt_nonneg C_hi])
    have hdl : 0 ≤ δ_B * lamStar ^ 2 := by positivity
    linarith only [heq, hsplit, hlo_sum, hhi_sum, hlo_bd, hhi_bd, hdl]
  -- Bound 4: `∑ χ ∈ F_rest, ∑ ψ ∈ F_rest, bY χ.modulus ψ.modulus * f7 χ * f7 ψ ≤ δ_B * lamStar ^ 2`
  have hbound4 : (∑ χ ∈ F_rest, ∑ ψ ∈ F_rest,
      aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ * aY.iw.f7 N P₂ ψ) ≤ δ_B * lamStar ^ 2 := by
    have heq : (∑ χ ∈ F_rest, ∑ ψ ∈ F_rest,
        aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ * aY.iw.f7 N P₂ ψ) =
        ∑ i ∈ S_rest, ∑ j ∈ S_rest, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j := by
      symm
      rw [aY.iw.N9]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.sum_comm]
      have h1 : (∑ j ∈ S_rest, ∑ ρ ∈ jP.tA χ (1 / 10000) ((N : ℝ) ^ 6),
          aY.iw.bY χ.modulus j.1.modulus * aY.iw.g8 N P₂ (χ, ρ) * aY.iw.g8 N P₂ j) =
          ∑ j ∈ S_rest, aY.iw.bY χ.modulus j.1.modulus * aY.iw.f7 N P₂ χ * aY.iw.g8 N P₂ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [aY.iw.f7, Finset.mul_sum, Finset.sum_mul]
      rw [h1, aY.iw.N9]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [show aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ * aY.iw.f7 N P₂ ψ =
          aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ *
            ∑ ρ' ∈ jP.tA ψ (1 / 10000) ((N : ℝ) ^ 6), aY.iw.g8 N P₂ (ψ, ρ') from rfl, Finset.mul_sum]
    have hsplit_inner : ∀ i ∈ S_rest, (∑ j ∈ S_rest, aY.iw.bY i.1.modulus j.1.modulus *
        aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) =
        (∑ j ∈ S_lo_r, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) +
        (∑ j ∈ S_hi_r, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) := by
      intro i _
      simp only [S_lo_r, S_hi_r, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases h : |j.2.im| ≤ (P₂ : ℝ) ^ 4 <;> simp [h, not_le.mpr, not_lt.mpr]
    have hsplit_outer : ∀ f : OAI.Ostmann.PrimitiveComplexCharacter × ℂ → ℝ,
        (∑ i ∈ S_rest, f i) = (∑ i ∈ S_lo_r, f i) + (∑ i ∈ S_hi_r, f i) := by
      intro f
      simp only [S_lo_r, S_hi_r, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : |i.2.im| ≤ (P₂ : ℝ) ^ 4 <;> simp [h, not_le.mpr, not_lt.mpr]
    have hsum_eq : (∑ i ∈ S_rest, ∑ j ∈ S_rest,
        aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) =
        (∑ i ∈ S_lo_r, ∑ j ∈ S_lo_r, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) +
        (∑ i ∈ S_lo_r, ∑ j ∈ S_hi_r, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) +
        (∑ i ∈ S_hi_r, ∑ j ∈ S_lo_r, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) +
        (∑ i ∈ S_hi_r, ∑ j ∈ S_hi_r, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) := by
      rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, hsplit_outer, hsplit_outer]
      ring
    have hll := haHv N P₂ η_DH (by linarith) hP2_ge1 hP2_2773 hη_DH0 S_lo_r S_lo_r
      hSlo_r.1 hSlo_r.2.1 hSlo_r.2.2.1 hSlo_r.2.2.2
      hSlo_r.1 hSlo_r.2.1
      (fun i hi => ⟨(hSlo_r.2.2.1 i hi).1, (hSlo_r.2.2.1 i hi).2.trans (by linarith [show 0 ≤ η_DH / Real.log (N : ℝ) by positivity])⟩)
      hSlo_r.2.2.2
    have hhl : (∑ i ∈ S_hi_r, ∑ j ∈ S_lo_r, aY.iw.bY i.1.modulus j.1.modulus *
        aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) ≤ 8 * C_hi * (N : ℝ) ^ (-(12 * θ₁)) :=
      hhi_r_lo.1.trans ((mul_le_mul_of_nonneg_right hrat_P2 (by linarith)).trans_eq (by ring))
    have hlh : (∑ i ∈ S_lo_r, ∑ j ∈ S_hi_r, aY.iw.bY i.1.modulus j.1.modulus *
        aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) ≤ 8 * C_hi * (N : ℝ) ^ (-(12 * θ₁)) := by
      rw [Finset.sum_comm]
      calc
        ∑ j ∈ S_hi_r, ∑ i ∈ S_lo_r, aY.iw.bY i.1.modulus j.1.modulus * aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j
            = ∑ j ∈ S_hi_r, ∑ i ∈ S_lo_r, aY.iw.bY j.1.modulus i.1.modulus * aY.iw.g8 N P₂ j * aY.iw.g8 N P₂ i := by
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro i _
              rw [aY.iw.aoa]; ring
        _ ≤ 8 * C_hi * (N : ℝ) ^ (-(12 * θ₁)) := hhl
    have hhh : (∑ i ∈ S_hi_r, ∑ j ∈ S_hi_r, aY.iw.bY i.1.modulus j.1.modulus *
        aY.iw.g8 N P₂ i * aY.iw.g8 N P₂ j) ≤ 8 * C_hi * (N : ℝ) ^ (-(12 * θ₁)) :=
      hhi_r_self.2.1.trans ((mul_le_mul_of_nonneg_right hrat_P2_sq (by linarith)).trans_eq (by ring))
    have hlo_bd : C_aHv * Real.exp (-η_DH / 1000) ≤ (δ_B / 2) * lamStar ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hexp_1000 (by linarith only [hC_aHv] : 0 ≤ C_aHv)
      have hexp_1 : 1 ≤ Real.exp η₀ := Real.one_le_exp (by linarith only [hη0])
      have hp_exp : 0 ≤ C_aHv * Real.exp η₀ := by positivity
      have h1 : C_aHv * (N : ℝ) ^ (-(1 / 16000 : ℝ)) ≤ (δ_B / 4) * lamStar ^ 2 :=
        h_crush_16k C_aHv (by linarith only [hC_aHv])
          (by dsimp [K_exp]; linarith only [Real.sqrt_nonneg C_aHv, hC_aAW, le_mul_of_one_le_right (by linarith only [hC_aHv] : 0 ≤ C_aHv) hexp_1])
      have h2 : C_aHv * Real.exp (-10 * E) * lamStar ^ 2 ≤ (δ_B / 4) * lamStar ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hch : C_aHv ≤ (C_aAW + C_aHv + 1) * Real.exp η₀ :=
          (by linarith only [hC_aAW] : C_aHv ≤ C_aAW + C_aHv + 1).trans
            (le_mul_of_one_le_right (by positivity) hexp_1)
        calc
          C_aHv * Real.exp (-10 * E)
              ≤ (C_aAW + C_aHv + 1) * Real.exp η₀ * Real.exp (-10 * E) :=
                mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le
          _ ≤ δ_B / 4 := hδ_lo
      linarith only [hmul, h1, h2]
    have hhi_bd : 24 * C_hi * (N : ℝ) ^ (-(12 * θ₁)) ≤ (δ_B / 4) * lamStar ^ 2 := by
      have hp_exp : 0 ≤ C_hi * Real.exp η₀ := by positivity
      exact h_crush_12th (24 * C_hi) (by positivity)
        (by dsimp [K_hi]; linarith only [hC_hi, hp_exp, Real.sqrt_nonneg C_hi])
    have hdl : 0 ≤ δ_B * lamStar ^ 2 := by positivity
    linarith only [heq, hsum_eq, hll, hhl, hlh, hhh, hlo_bd, hhi_bd, hdl]
  exact ⟨hbound1, hbound2, hbound3, hbound4⟩

set_option maxHeartbeats 4000000 in
private lemma major_arcs_branch_B (η₀ θ₁ c_DH c'_DH C_Sw C_Ex δ_B : ℝ)
    (hη0 : 1 ≤ η₀) (hθ0 : 0 < θ₁) (hθ16 : 16 * θ₁ ≤ 1 / 1000)
    (hcDH : 0 < c_DH) (hcDH' : 0 < c'_DH)
    (hDH1 : ∀ (r₁ : ℕ) [NeZero r₁] (χ₁ : DirichletCharacter ℂ r₁) (β₁ : ℝ) (ρ₀ : ℂ) (T : ℝ),
      χ₁.IsPrimitive → χ₁ ≠ 1 → χ₁ ^ 2 = 1 →
      β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 →
      0 < ρ₀.re → riemannZeta ρ₀ = 0 →
      0 ≤ T → |ρ₀.im| ≤ T →
        min (1 / 8 : ℝ)
          (c_DH / Goldbach.logHeight r₁ T * Real.log (c'_DH / ((1 - β₁) * Goldbach.logHeight r₁ T))) ≤ 1 - ρ₀.re)
    (hθ24 : 24 * θ₁ ≤ c'_DH) (hθE168 : 20 ≤ c_DH / (168 * θ₁))
    (hC_Sw : 0 < C_Sw)
    (hSw : ∀ (χ : OAI.Ostmann.PrimitiveComplexCharacter) (N Y : ℕ) (P : ℝ),
      2 ≤ N → 1 ≤ Real.log (N : ℝ) → 4 ≤ Y → Y ≤ N → N ≤ 11 * Y →
      1 ≤ P → (χ.modulus : ℝ) ≤ P → P ≤ (N : ℝ) →
      aY.jR.g5 (S_w_char ((Finset.Ioc Y N).filter Nat.Prime) χ.character)
          (P / ((χ.modulus : ℝ) * N)) ≤
        C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P χ + aY.iw.primeError N P χ))
    (hC_Ex : 0 < C_Ex)
    (hEx : ∀ (χ₁ : OAI.Ostmann.PrimitiveComplexCharacter) (N Y : ℕ) (P β₁ : ℝ),
      2 ≤ N → 1 ≤ Real.log (N : ℝ) → 4 ≤ Y → Y ≤ N → N ≤ 11 * Y →
      1 ≤ P → (χ₁.modulus : ℝ) ≤ P → P ≤ (N : ℝ) →
      χ₁.character ^ 2 = 1 → 3 / 4 < β₁ → β₁ < 1 → χ₁.L (β₁ : ℂ) = 0 →
      analyticOrderNatAt χ₁.L (β₁ : ℂ) = 1 →
      aY.jR.g5 (E_ex N Y χ₁ β₁) (P / ((χ₁.modulus : ℝ) * N)) ≤
        C_Ex * Real.sqrt (N : ℝ) * (f7_erase N P χ₁ β₁ + aY.iw.primeError N P χ₁))
    (hδB : 0 < δ_B) (hδ_1 : δ_B ≤ 1)
    (hδ_Ex1 : C_Ex * δ_B ≤ 1 / 4)
    (hδ_tot : (48 * C_Ex + 16 * aY.jR.rJ * C_Sw + 2 * aY.jR.rJ * C_Sw ^ 2) * δ_B ≤ Binary13.Products.dO / 256)
    (N_B0 : ℕ) (hB0_1000 : 1000 ≤ N_B0)
    (hB0 : ∀ N : ℕ, N_B0 ≤ N →
      ∀ (χ₁ : OAI.Ostmann.PrimitiveComplexCharacter) (β₁ : ℝ),
        χ₁.modulus ≤ ⌊(N : ℝ) ^ θ₁⌋₊ → χ₁.character ^ 2 = 1 →
        1 - η₀ / Real.log (N : ℝ) < β₁ → β₁ < 1 → χ₁.L (β₁ : ℂ) = 0 →
        analyticOrderNatAt χ₁.L (β₁ : ℂ) = 1 →
        let P₂ := ⌊(N : ℝ) ^ (4 * θ₁)⌋₊
        let lamStar := min 1 ((1 - β₁) * Real.log (N : ℝ))
        f7_erase N P₂ χ₁ β₁ ≤ δ_B * lamStar ^ 2 ∧
        (∑ ψ ∈ (aY.jR.sK P₂).erase χ₁,
            (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₂ ψ) ≤ δ_B * lamStar ^ 2 ∧
        (∑ ψ ∈ (aY.jR.sK P₂).erase χ₁,
            aY.iw.bY χ₁.modulus ψ.modulus * aY.iw.f7 N P₂ ψ) ≤ δ_B * lamStar ^ 2 ∧
        (∑ χ ∈ (aY.jR.sK P₂).erase χ₁, ∑ ψ ∈ (aY.jR.sK P₂).erase χ₁,
            aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ * aY.iw.f7 N P₂ ψ) ≤
          δ_B * lamStar ^ 2) :
    ∃ N_B : ℕ, 1000 ≤ N_B ∧ ∀ N : ℕ, N_B ≤ N →
      ∀ (χ₁ : OAI.Ostmann.PrimitiveComplexCharacter) (β₁ : ℝ),
        χ₁ ∈ aY.jR.sK ⌊(N : ℝ) ^ θ₁⌋₊ → χ₁.character ^ 2 = 1 →
        1 - η₀ / Real.log (N : ℝ) < β₁ → β₁ < 1 → χ₁.L (β₁ : ℂ) = 0 →
        analyticOrderNatAt χ₁.L (β₁ : ℂ) = 1 →
        ∀ m : ℕ, N / 2 < m → m ≤ N → Even m →
          (Binary13.Products.dO / 64) * kG.singular m * (N : ℝ) *
              (min 1 ((1 - β₁) * Real.log (N : ℝ))) ^ 2 ≤
            (tB_w ((Finset.Ioc (N / 10) N).filter Nat.Prime) N ⌊(N : ℝ) ^ (4 * θ₁)⌋₊ m).re := by
  let d0 : ℝ := Binary13.Products.dO
  have hd0 : 0 < d0 := Binary13.Products.qQ
  have hrJ : 0 < aY.jR.rJ := aY.jR.Wl
  obtain ⟨C_E1, hC_E1, hE1⟩ := g5_E1_w_le
  obtain ⟨C_MT, hC_MT, hMT⟩ := aY.adw.aMT (by positivity : (0 : ℝ) < θ₁ / 5)
  obtain ⟨C_DN, hC_DN, hDN⟩ := DN_gen_approx (by positivity : (0 : ℝ) < θ₁ / 5)
  obtain ⟨c_S0, hcS0, hsiegel⟩ := siegel_beta_lower_eps (θ₁ / 2) (by linarith) (by linarith)
  let c_min : ℝ := min 1 (c_S0 ^ 2)
  have hc_min : 0 < c_min := lt_min zero_lt_one (sq_pos_of_pos hcS0)
  let ε_ko : ℝ := min (1 / (4 * C_E1)) (d0 / (65536 * C_E1))
  have hε_ko : 0 < ε_ko := lt_min (by positivity) (by positivity)
  obtain ⟨N_ko, hN_ko2, hko⟩ := ko_dh_bound θ₁ c_DH c'_DH hcDH hcDH' hDH1 hθ0 hθ16 hθ24 hθE168 η₀ ε_ko hη0 hε_ko
  have hθ_sq1 : θ₁ ^ 2 < 13 * θ₁ / 10 := by nlinarith
  have hθ_sq2 : θ₁ ^ 2 < 2499 / 5000 - 16 * θ₁ := by nlinarith
  have h_log_atTop : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N_log, hN_log⟩ := Filter.eventually_atTop.1 (h_log_atTop.eventually_ge_atTop (max 2 (4 * η₀)))
  have h_P2_atTop : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (4 * θ₁)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N_P2, hN_P2⟩ := Filter.eventually_atTop.1 (h_P2_atTop.eventually_ge_atTop 2)
  have h_dec : Filter.Tendsto (fun N : ℕ => 30 * (N : ℝ) ^ (8 * θ₁ - 1)) Filter.atTop (𝓝 0) := by
    have hpow : 0 < 1 - 8 * θ₁ := by linarith only [hθ16]
    have h1 := ((tendsto_rpow_neg_atTop hpow).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 30
    simpa only [mul_zero, Function.comp_apply, neg_sub] using h1
  obtain ⟨N_dec, hN_dec⟩ := Filter.eventually_atTop.1 (h_dec.eventually_le_const zero_lt_one)
  let K_13 : ℝ := 2 * Real.sqrt 2 * (C_MT + 3 * C_DN) + 1
  have hK_13 : 0 < K_13 := by positivity
  have h_1310 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(13 * θ₁ / 10 - θ₁ ^ 2))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith only [hθ_sq1] : 0 < 13 * θ₁ / 10 - θ₁ ^ 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N_1310, hN_1310⟩ := Filter.eventually_atTop.1
    (h_1310.eventually_le_const (by positivity : 0 < (d0 / (1024 * K_13)) * c_min))
  let M_pe : ℝ := 64 * (1 + C_E1 + C_Ex + aY.jR.rJ * C_Sw + aY.jR.rJ * C_Sw ^ 2)
  have hM_pe : 0 < M_pe := by positivity
  let ε_pe : ℝ := min 1 ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe)
  have hε_pe : 0 < ε_pe := lt_min zero_lt_one (by positivity)
  have h_pe_exp : 0 < 2499 / 5000 - 16 * θ₁ - θ₁ ^ 2 := by linarith only [hθ_sq2]
  have h_pe : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2499 / 5000 - 16 * θ₁ - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 3)
      Filter.atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) h_pe_exp).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.rpow_neg hN0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_comm]
  obtain ⟨N_pe, hN_pe⟩ := Filter.eventually_atTop.1 (h_pe.eventually_le_const (by positivity : 0 < ε_pe * c_min))
  let N_B : ℕ := max (max (max N_B0 N_ko) (max N_log N_P2)) (max N_dec (max N_1310 N_pe))
  refine ⟨N_B, by omega, ?_⟩
  intro N hN χ₁ β₁ hχ₁_P1 hsq₁ hβ_lo hβ_hi hzβ hordβ m hm_lo hm_hi he
  have hN1000 : 1000 ≤ N := le_trans hB0_1000 (by omega)
  have hN2 : 2 ≤ N := by omega
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hm0 : 0 < m := by omega
  have hlog_bd : max 2 (4 * η₀) ≤ Real.log (N : ℝ) := hN_log N (by omega)
  have hlog2 : 2 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlog_bd
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by linarith only [hlog2]
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog2]
  have hβ_34 : 3 / 4 < β₁ := by
    have h4η : 4 * η₀ ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hlog_bd
    have : η₀ / Real.log (N : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlog_pos (by norm_num)]; linarith only [h4η]
    linarith only [hβ_lo, this]
  have hβ_pos : 0 < β₁ := by linarith only [hβ_34]
  let Y := N / 10
  let F := (Finset.Ioc Y N).filter Nat.Prime
  let P₁ := ⌊(N : ℝ) ^ θ₁⌋₊
  let P₂ := ⌊(N : ℝ) ^ (4 * θ₁)⌋₊
  have hq₁ : χ₁.modulus ≤ P₁ := aY.jR.awb hχ₁_P1
  have hP2_rpow : (2 : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) := hN_P2 N (by omega)
  have hP2_lt : (N : ℝ) ^ (4 * θ₁) < (P₂ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hP2_ge1_nat : 1 ≤ P₂ := by
    by_contra! h0
    have hz : P₂ = 0 := Nat.lt_one_iff.mp h0
    rw [hz, Nat.cast_zero, zero_add] at hP2_lt
    linarith only [hP2_rpow, hP2_lt]
  have hP2_ge1 : (1 : ℝ) ≤ P₂ := by exact_mod_cast hP2_ge1_nat
  have hP2_pos : (0 : ℝ) < P₂ := by positivity
  have hP2_le : (P₂ : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) := Nat.floor_le (by positivity)
  have hP2_half : (N : ℝ) ^ (4 * θ₁) / 2 ≤ P₂ := by linarith only [hP2_rpow, hP2_lt]
  have hP1_le_P2 : P₁ ≤ P₂ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hθ0]))
  have hχ₁_P2 : χ₁ ∈ aY.jR.sK P₂ := sK_subset_of_le hP1_le_P2 hχ₁_P1
  have hq₁_P2_nat : χ₁.modulus ≤ P₂ := hq₁.trans hP1_le_P2
  have hq₁_P2 : (χ₁.modulus : ℝ) ≤ P₂ := by exact_mod_cast hq₁_P2_nat
  have hq₁_N : (χ₁.modulus : ℝ) ≤ (N : ℝ) ^ θ₁ :=
    (by exact_mod_cast hq₁ : (χ₁.modulus : ℝ) ≤ P₁).trans (Nat.floor_le (by positivity))
  have hP2_lt_Y : 2 * P₂ * P₂ < Y := by
    have hd : 30 * (N : ℝ) ^ (8 * θ₁ - 1) ≤ 1 := hN_dec N (by omega)
    have hmul : 30 * ((P₂ : ℝ) * (P₂ : ℝ)) ≤ (N : ℝ) := by
      have hsq : (P₂ : ℝ) ^ 2 ≤ ((N : ℝ) ^ (4 * θ₁)) ^ 2 := pow_le_pow_left₀ hP2_pos.le hP2_le 2
      have h8θ : ((N : ℝ) ^ (4 * θ₁)) ^ 2 = (N : ℝ) ^ (8 * θ₁) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; ring
      calc
        30 * ((P₂ : ℝ) * (P₂ : ℝ)) = 30 * (P₂ : ℝ) ^ 2 := by ring
        _ ≤ 30 * (N : ℝ) ^ (8 * θ₁) := by nlinarith only [hsq, h8θ]
        _ = (30 * (N : ℝ) ^ (8 * θ₁ - 1)) * (N : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add_one hN0.ne']; congr 2; ring
        _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hd hN0.le
        _ = N := one_mul _
    have hnat : 30 * (P₂ * P₂) ≤ N := by exact_mod_cast hmul
    have h1P : 1 ≤ P₂ * P₂ := Nat.mul_pos hP2_ge1_nat hP2_ge1_nat
    dsimp [Y]; rw [mul_assoc 2 P₂ P₂]; omega
  have hbudget : 2 * P₂ * P₂ < N := lt_of_lt_of_le hP2_lt_Y (Nat.div_le_self N 10)
  have hPN : P₂ ≤ N := by nlinarith [hP2_ge1_nat]
  have hP2_leN : (P₂ : ℝ) ≤ N := by exact_mod_cast hPN
  have hF_prim : ∀ p ∈ F, p.Prime ∧ P₂ < p := by
    intro p hp
    have hmp := Finset.mem_filter.mp hp
    have hpY : Y < p := (Finset.mem_Ioc.mp hmp.1).1
    exact ⟨hmp.2, by nlinarith [hP2_ge1_nat]⟩
  have hY4 : 4 ≤ Y := by dsimp [Y]; omega
  have hYN : Y ≤ N := Nat.div_le_self N 10
  have hKY : N ≤ 11 * Y := by dsimp [Y]; omega
  have hP2N_le : (P₂ : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN0 (by norm_num)]
    exact_mod_cast (by nlinarith [hP2_ge1_nat] : P₂ * 2 ≤ 1 * N)
  have hP2qN_le : (P₂ : ℝ) / ((χ₁.modulus : ℝ) * N) ≤ 1 / 2 := by
    refine le_trans (div_le_div_of_nonneg_left hP2_pos.le (by positivity) ?_) hP2N_le
    exact le_mul_of_one_le_left hN0.le (by exact_mod_cast χ₁.positive)
  let lamN : ℝ := (1 - β₁) * Real.log (N : ℝ)
  let lamStar : ℝ := min 1 lamN
  have hlam_pos : 0 < lamN := mul_pos (by linarith) hlog_pos
  have hlams_pos : 0 < lamStar := lt_min zero_lt_one hlam_pos
  have hlams_le1 : lamStar ≤ 1 := min_le_left _ _
  have hlams_sq_le1 : lamStar ^ 2 ≤ 1 := by nlinarith
  -- Lower bound `lamStar^2 ≥ c_min * N^(-θ₁^2)`:
  have hlams_sq_min : c_min * (N : ℝ) ^ (-(θ₁ ^ 2)) ≤ lamStar ^ 2 := by
    by_cases hl1 : 1 ≤ lamN
    · rw [show lamStar = 1 from min_eq_left hl1, one_pow]
      have hmin1 : c_min ≤ 1 := min_le_left _ _
      have hN_le1 : (N : ℝ) ^ (-(θ₁ ^ 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr (sq_nonneg _))
      nlinarith [Real.rpow_nonneg hN0.le (-(θ₁ ^ 2))]
    · push Not at hl1
      rw [show lamStar = lamN from min_eq_right hl1.le]
      letI : NeZero χ₁.modulus := ⟨χ₁.positive.ne'⟩
      have hsieg := hsiegel χ₁.modulus χ₁.character χ₁.primitive χ₁.nontrivial hsq₁ β₁ hβ_hi hzβ
      have h1β : c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) ≤ 1 - β₁ := by
        refine le_trans ?_ hsieg
        apply mul_le_mul_of_nonneg_left _ hcS0.le
        calc
          (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) = ((N : ℝ) ^ θ₁) ^ (-(θ₁ / 2)) := by
            rw [← Real.rpow_mul hN0.le]; congr 1; ring
          _ ≤ (χ₁.modulus : ℝ) ^ (-(θ₁ / 2)) :=
            Real.rpow_le_rpow_of_nonpos (by exact_mod_cast χ₁.positive) hq₁_N (by linarith)
      have hlam_lo : c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) ≤ lamN := by
        dsimp [lamN]
        calc
          c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2)) ≤ (1 - β₁) * 1 := (mul_one (1 - β₁)).symm ▸ h1β
          _ ≤ (1 - β₁) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hsq' : (c_S0 * (N : ℝ) ^ (-(θ₁ ^ 2 / 2))) ^ (2 : ℕ) ≤ lamN ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hlam_lo 2
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(θ₁ ^ 2 / 2))) 2, ← Real.rpow_mul hN0.le] at hsq'
      have hpow_eq : (-(θ₁ ^ 2 / 2)) * ((2 : ℕ) : ℝ) = -(θ₁ ^ 2) := by push_cast; ring
      rw [hpow_eq] at hsq'
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hN0.le _)) hsq'
  -- Obtain zero-density bounds from `hB0`:
  obtain ⟨hf7_er, hrest_w, hχ_rest, hrest_quad⟩ := hB0 N (by omega) χ₁ β₁ hq₁ hsq₁ hβ_lo hβ_hi hzβ hordβ
  -- Crush `primeError` and `N^(-13*θ₁/10)` terms uniformly:
  have hpe_bd : (P₂ : ℝ) ^ 4 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
      ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2 := by
    have hraw := hN_pe N (by omega)
    have hpow4 : (P₂ : ℝ) ^ 4 ≤ (N : ℝ) ^ (16 * θ₁) := by
      calc
        (P₂ : ℝ) ^ 4 ≤ ((N : ℝ) ^ (4 * θ₁)) ^ 4 := pow_le_pow_left₀ hP2_pos.le hP2_le 4
        _ = (N : ℝ) ^ (16 * θ₁) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; ring
    have hsp : (N : ℝ) ^ (16 * θ₁) * (N : ℝ) ^ (-2499 / 5000 : ℝ) =
        (N : ℝ) ^ (-(2499 / 5000 - 16 * θ₁ - θ₁ ^ 2)) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
    have he_le : ε_pe ≤ (min (1 / 4 : ℝ) (d0 / 65536)) / M_pe := min_le_right _ _
    calc
      (P₂ : ℝ) ^ 4 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3
          ≤ (N : ℝ) ^ (16 * θ₁) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by gcongr
      _ = ((N : ℝ) ^ (-(2499 / 5000 - 16 * θ₁ - θ₁ ^ 2)) * (Real.log (N : ℝ)) ^ 3) *
            (N : ℝ) ^ (-(θ₁ ^ 2)) := by rw [hsp]; ring
      _ ≤ (ε_pe * c_min) * (N : ℝ) ^ (-(θ₁ ^ 2)) :=
            mul_le_mul_of_nonneg_right hraw (Real.rpow_nonneg hN0.le _)
      _ = ε_pe * (c_min * (N : ℝ) ^ (-(θ₁ ^ 2))) := by ring
      _ ≤ ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2 :=
            mul_le_mul he_le hlams_sq_min (by positivity) (by positivity)
  have hpe3_bd : (P₂ : ℝ) ^ 3 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
      ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2 := by
    have h34 : (P₂ : ℝ) ^ 3 ≤ (P₂ : ℝ) ^ 4 := by
      calc (P₂ : ℝ) ^ 3 = (P₂ : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (P₂ : ℝ) ^ 3 * (P₂ : ℝ) := mul_le_mul_of_nonneg_left hP2_ge1 (by positivity)
        _ = (P₂ : ℝ) ^ 4 := by ring
    exact (by gcongr : (P₂ : ℝ) ^ 3 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
      (P₂ : ℝ) ^ 4 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3).trans hpe_bd
  have herr1_bd : (P₂ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
      ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2 := by
    have h13 : (P₂ : ℝ) ≤ (P₂ : ℝ) ^ 3 := le_self_pow₀ hP2_ge1 (by norm_num)
    exact (by gcongr : (P₂ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
      (P₂ : ℝ) ^ 3 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3).trans hpe3_bd
  have hpe_1 : aY.iw.primeError N P₂ χ₁ ≤ ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2 := by
    have h1 : aY.iw.primeError N P₂ χ₁ ≤ (P₂ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
      unfold aY.iw.primeError
      have hq1 : (1 : ℝ) ≤ χ₁.modulus := by exact_mod_cast χ₁.positive
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_self hP2_pos.le hq1)
        (Real.rpow_nonneg hN0.le _)) (by positivity)
    exact h1.trans herr1_bd
  have h13_bd : K_13 * (N : ℝ) ^ (-(13 * θ₁ / 10)) ≤ (d0 / 1024) * lamStar ^ 2 := by
    have hraw := hN_1310 N (by omega)
    have hsp : (N : ℝ) ^ (-(13 * θ₁ / 10)) = (N : ℝ) ^ (-(13 * θ₁ / 10 - θ₁ ^ 2)) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hK : K_13 * (N : ℝ) ^ (-(13 * θ₁ / 10 - θ₁ ^ 2)) ≤ (d0 / 1024) * c_min := by
      calc
        K_13 * (N : ℝ) ^ (-(13 * θ₁ / 10 - θ₁ ^ 2))
            ≤ K_13 * ((d0 / (1024 * K_13)) * c_min) :=
              mul_le_mul_of_nonneg_left hraw hK_13.le
        _ = (d0 / 1024) * c_min := by field_simp [hK_13.ne']
    calc
      K_13 * (N : ℝ) ^ (-(13 * θ₁ / 10))
          = (K_13 * (N : ℝ) ^ (-(13 * θ₁ / 10 - θ₁ ^ 2))) * (N : ℝ) ^ (-(θ₁ ^ 2)) := by rw [hsp]; ring
      _ ≤ ((d0 / 1024) * c_min) * (N : ℝ) ^ (-(θ₁ ^ 2)) :=
            mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hN0.le _)
      _ = (d0 / 1024) * (c_min * (N : ℝ) ^ (-(θ₁ ^ 2))) := by ring
      _ ≤ (d0 / 1024) * lamStar ^ 2 := mul_le_mul_of_nonneg_left hlams_sq_min (by positivity)
  have hc8_bd : aY.d5.c8 m ≤ 2 * kG.singular m := c8_le_two_singular hm0 he
  have hsing_pos : 0 < kG.singular m := kG.Qy m
  have hP2_root : (N : ℝ) ^ (2 * θ₁) / Real.sqrt 2 ≤ (P₂ : ℝ) ^ (1 / 2 : ℝ) := by
    have hh : (N : ℝ) ^ (2 * θ₁) = ((N : ℝ) ^ (4 * θ₁)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hN0.le]; congr 1; ring
    have hs : ((N : ℝ) ^ (4 * θ₁) / 2) ^ (1 / 2 : ℝ) ≤ (P₂ : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hP2_half (by norm_num)
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), ← hh, Real.inv_rpow (by norm_num),
      ← Real.sqrt_eq_rpow 2, ← div_eq_mul_inv] at hs
    exact hs
  -- Step B1: `g5 E1_w`, `g5 S_w_char 1`, `g5 E_ex`, `g5 S_w_char χ₁`
  have hE1_g5 : aY.jR.g5 (E1_w N Y) ((P₂ : ℝ) / (N : ℝ)) ≤
      (min (1 / 2 : ℝ) (d0 / 32768)) * lamStar ^ 2 * Real.sqrt (N : ℝ) := by
    have hb0 := hE1 N Y P₂ hN2 hlog_ge1 hY4 hYN hKY hP2_ge1 hP2_leN
    have hko_bd := hko N (by omega) χ₁ β₁ hq₁ hsq₁ hβ_lo hβ_hi hzβ
    have hko_t : C_E1 * oc.ko (1 / 10000) ((N : ℝ) ^ 6) N ((N : ℝ) / P₂) ≤
        (min (1 / 4 : ℝ) (d0 / 65536)) * lamStar ^ 2 := by
      have hm1 : ε_ko ≤ (min (1 / 4 : ℝ) (d0 / 65536)) / C_E1 := by
        rw [le_div_iff₀ hC_E1]
        refine le_min ?_ ?_
        · have h := min_le_left (1 / (4 * C_E1)) (d0 / (65536 * C_E1))
          calc
            ε_ko * C_E1 ≤ (1 / (4 * C_E1)) * C_E1 := mul_le_mul_of_nonneg_right h hC_E1.le
            _ = 1 / 4 := by field_simp [hC_E1.ne']
        · have h := min_le_right (1 / (4 * C_E1)) (d0 / (65536 * C_E1))
          calc
            ε_ko * C_E1 ≤ (d0 / (65536 * C_E1)) * C_E1 := mul_le_mul_of_nonneg_right h hC_E1.le
            _ = d0 / 65536 := by field_simp [hC_E1.ne']
      calc
        C_E1 * oc.ko (1 / 10000) ((N : ℝ) ^ 6) N ((N : ℝ) / P₂)
            ≤ C_E1 * (ε_ko * lamStar ^ 2) := mul_le_mul_of_nonneg_left hko_bd hC_E1.le
        _ ≤ C_E1 * (((min (1 / 4 : ℝ) (d0 / 65536)) / C_E1) * lamStar ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)) hC_E1.le
        _ = (min (1 / 4 : ℝ) (d0 / 65536)) * lamStar ^ 2 := by field_simp [hC_E1.ne']
    have herr_t : C_E1 * ((P₂ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) ≤
        (min (1 / 4 : ℝ) (d0 / 65536)) * lamStar ^ 2 := by
      have hcM : C_E1 / M_pe ≤ 1 := by
        have hpos : 0 ≤ aY.jR.rJ * C_Sw + aY.jR.rJ * C_Sw ^ 2 := by positivity
        exact (div_le_one hM_pe).mpr (by dsimp [M_pe]; linarith only [hC_E1, hC_Ex, hpos])
      calc
        C_E1 * ((P₂ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3)
            ≤ C_E1 * (((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2) :=
              mul_le_mul_of_nonneg_left herr1_bd hC_E1.le
        _ = (C_E1 / M_pe) * ((min (1 / 4 : ℝ) (d0 / 65536)) * lamStar ^ 2) := by ring
        _ ≤ 1 * ((min (1 / 4 : ℝ) (d0 / 65536)) * lamStar ^ 2) :=
              mul_le_mul_of_nonneg_right hcM (by positivity)
        _ = _ := one_mul _
    calc
      aY.jR.g5 (E1_w N Y) ((P₂ : ℝ) / (N : ℝ))
          ≤ Real.sqrt (N : ℝ) * (C_E1 * oc.ko (1 / 10000) ((N : ℝ) ^ 6) N ((N : ℝ) / P₂) +
              C_E1 * ((P₂ : ℝ) * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3)) := by
            exact hb0.trans_eq (by ring)
      _ ≤ Real.sqrt (N : ℝ) * ((min (1 / 4 : ℝ) (d0 / 65536)) * lamStar ^ 2 +
            (min (1 / 4 : ℝ) (d0 / 65536)) * lamStar ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hko_t herr_t) (Real.sqrt_nonneg _)
      _ = (2 * min (1 / 4 : ℝ) (d0 / 65536)) * lamStar ^ 2 * Real.sqrt (N : ℝ) := by ring
      _ = (min (1 / 2 : ℝ) (d0 / 32768)) * lamStar ^ 2 * Real.sqrt (N : ℝ) := by
            rcases min_cases (1 / 4 : ℝ) (d0 / 65536) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, min_eq_left (by linarith only [h2])]; ring
            · rw [h1, min_eq_right (by linarith only [h2])]; ring
  have hE1_half : aY.jR.g5 (E1_w N Y) ((P₂ : ℝ) / (N : ℝ)) ≤ (1 / 2) * Real.sqrt (N : ℝ) :=
    hE1_g5.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hlams_sq_le1 |>.trans (min_le_left _ _)) (Real.sqrt_nonneg _))
  have hSw1_bd : aY.jR.g5 (S_w_char F (1 : DirichletCharacter ℂ 1)) ((P₂ : ℝ) / (N : ℝ)) ≤
      2 * Real.sqrt (N : ℝ) := by
    have hsum_eq : S_w_char F (1 : DirichletCharacter ℂ 1) = fun t => E1_w N Y t + CX.jW N Y t := by
      ext t; simp [S_w_char_one_eq, E1_w, F]
    rw [hsum_eq]
    have hj := g5_jW_le N Y hP2N_le
    exact (g5_add_le (continuous_E1_w N Y) (CX.NV N Y) _).trans
      ((add_le_add hE1_half hj).trans (by linarith only [Real.sqrt_nonneg (N : ℝ)]))
  have hE_ex_g5 : aY.jR.g5 (E_ex N Y χ₁ β₁) ((P₂ : ℝ) / ((χ₁.modulus : ℝ) * N)) ≤
      (C_Ex * δ_B + (1 / 4 : ℝ)) * lamStar ^ 2 * Real.sqrt (N : ℝ) := by
    have hb0 := hEx χ₁ N Y P₂ β₁ hN2 hlog_ge1 hY4 hYN hKY hP2_ge1 hq₁_P2 hP2_leN hsq₁ hβ_34 hβ_hi hzβ hordβ
    have hcM : C_Ex / M_pe ≤ 1 := by
      have hpos : 0 ≤ aY.jR.rJ * C_Sw + aY.jR.rJ * C_Sw ^ 2 := by positivity
      exact (div_le_one hM_pe).mpr (by dsimp [M_pe]; linarith only [hC_E1, hC_Ex, hpos])
    have hpe' : C_Ex * aY.iw.primeError N P₂ χ₁ ≤ (1 / 4) * lamStar ^ 2 := by
      calc
        C_Ex * aY.iw.primeError N P₂ χ₁
            ≤ C_Ex * (((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2) :=
              mul_le_mul_of_nonneg_left hpe_1 hC_Ex.le
        _ = (C_Ex / M_pe) * ((min (1 / 4 : ℝ) (d0 / 65536)) * lamStar ^ 2) := by ring
        _ ≤ 1 * ((1 / 4) * lamStar ^ 2) :=
              mul_le_mul hcM (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (by positivity) zero_le_one
        _ = _ := one_mul _
    calc
      aY.jR.g5 (E_ex N Y χ₁ β₁) ((P₂ : ℝ) / ((χ₁.modulus : ℝ) * N))
          ≤ Real.sqrt (N : ℝ) * (C_Ex * f7_erase N P₂ χ₁ β₁ + C_Ex * aY.iw.primeError N P₂ χ₁) :=
            hb0.trans_eq (by ring)
      _ ≤ Real.sqrt (N : ℝ) * (C_Ex * (δ_B * lamStar ^ 2) + (1 / 4) * lamStar ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hf7_er hC_Ex.le) hpe')
              (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hE_ex_g5_err : aY.jR.g5 (E_ex N Y χ₁ β₁) ((P₂ : ℝ) / ((χ₁.modulus : ℝ) * N)) ≤
      (C_Ex * δ_B + (d0 / 65536)) * lamStar ^ 2 * Real.sqrt (N : ℝ) := by
    have hb0 := hEx χ₁ N Y P₂ β₁ hN2 hlog_ge1 hY4 hYN hKY hP2_ge1 hq₁_P2 hP2_leN hsq₁ hβ_34 hβ_hi hzβ hordβ
    have hcM : C_Ex / M_pe ≤ 1 := by
      have hpos : 0 ≤ aY.jR.rJ * C_Sw + aY.jR.rJ * C_Sw ^ 2 := by positivity
      exact (div_le_one hM_pe).mpr (by dsimp [M_pe]; linarith only [hC_E1, hC_Ex, hpos])
    have hpe' : C_Ex * aY.iw.primeError N P₂ χ₁ ≤ (d0 / 65536) * lamStar ^ 2 := by
      calc
        C_Ex * aY.iw.primeError N P₂ χ₁
            ≤ C_Ex * (((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2) :=
              mul_le_mul_of_nonneg_left hpe_1 hC_Ex.le
        _ = (C_Ex / M_pe) * ((min (1 / 4 : ℝ) (d0 / 65536)) * lamStar ^ 2) := by ring
        _ ≤ 1 * ((d0 / 65536) * lamStar ^ 2) :=
              mul_le_mul hcM (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (by positivity) zero_le_one
        _ = _ := one_mul _
    calc
      aY.jR.g5 (E_ex N Y χ₁ β₁) ((P₂ : ℝ) / ((χ₁.modulus : ℝ) * N))
          ≤ Real.sqrt (N : ℝ) * (C_Ex * f7_erase N P₂ χ₁ β₁ + C_Ex * aY.iw.primeError N P₂ χ₁) :=
            hb0.trans_eq (by ring)
      _ ≤ Real.sqrt (N : ℝ) * (C_Ex * (δ_B * lamStar ^ 2) + (d0 / 65536) * lamStar ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hf7_er hC_Ex.le) hpe')
              (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hSwχ₁_bd : aY.jR.g5 (S_w_char F χ₁.character) ((P₂ : ℝ) / ((χ₁.modulus : ℝ) * N)) ≤
      2 * Real.sqrt (N : ℝ) := by
    have hsum_eq : S_w_char F χ₁.character = fun t => E_ex N Y χ₁ β₁ t + (-J_beta N Y β₁ t) := by
      ext t; simp [E_ex, F]
    have hc_Ex : Continuous (E_ex N Y χ₁ β₁) :=
      (continuous_S_w_char _ _).add (continuous_J_beta N Y β₁)
    have hE_half : aY.jR.g5 (E_ex N Y χ₁ β₁) ((P₂ : ℝ) / ((χ₁.modulus : ℝ) * N)) ≤ (1 / 2) * Real.sqrt (N : ℝ) := by
      calc
        _ ≤ (C_Ex * δ_B + 1 / 4) * lamStar ^ 2 * Real.sqrt (N : ℝ) := hE_ex_g5
        _ ≤ (1 / 4 + 1 / 4) * 1 * Real.sqrt (N : ℝ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hδ_Ex1]) hlams_sq_le1
                (sq_nonneg _) (by positivity)) (Real.sqrt_nonneg _)
        _ = (1 / 2) * Real.sqrt (N : ℝ) := by ring
    have hJ_bd : aY.jR.g5 (fun t => -J_beta N Y β₁ t) ((P₂ : ℝ) / ((χ₁.modulus : ℝ) * N)) ≤ Real.sqrt (N : ℝ) := by
      rw [g5_neg]; exact g5_J_beta_le N Y hβ_hi.le hP2qN_le
    rw [hsum_eq]
    have h_sr := Real.sqrt_nonneg (N : ℝ)
    exact (g5_add_le hc_Ex (continuous_J_beta N Y β₁).neg _).trans
      ((add_le_add hE_half hJ_bd).trans (by linarith only [h_sr]))
  -- Step B2: Main 4 terms approximation
  letI : NeZero χ₁.modulus := ⟨χ₁.positive.ne'⟩
  have hE1_d0 : aY.jR.g5 (E1_w N Y) ((P₂ : ℝ) / (N : ℝ)) ≤
      (d0 / 32768) * lamStar ^ 2 * Real.sqrt (N : ℝ) :=
    hE1_g5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      (Real.sqrt_nonneg _))
  have hm_pow : (m : ℝ) ^ (θ₁ / 5) ≤ (N : ℝ) ^ (θ₁ / 5) :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm_hi) (by positivity)
  have h11_err : ‖gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) -
      aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m * (CX.l6 N Y m : ℂ)‖ ≤
      (d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    have hSw1_eq : (fun t => S_w_char F (1 : DirichletCharacter ℂ 1) t - CX.jW N Y t) = E1_w N Y := by
      ext t; simp [S_w_char_one_eq, E1_w, F]
    have hgen := gT_w_gen_sub_le F N P₂ m (by omega) hm0 he
      (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
      isPrimitive_one_level_one isPrimitive_one_level_one (CX.jW N Y) (CX.jW N Y) (CX.NV N Y) (CX.NV N Y)
    simp only [Nat.lcm_self, Nat.cast_one, one_mul, hSw1_eq, DN_eq_gen] at hgen
    have he1 : ‖gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) -
        aY.adw.DN N Y P₂ m‖ ≤
        (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hN0.le
      calc
        _ ≤ 4 * (2 * kG.singular m) *
              (((d0 / 32768) * lamStar ^ 2 * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) +
                Real.sqrt (N : ℝ) * ((d0 / 32768) * lamStar ^ 2 * Real.sqrt (N : ℝ))) := by
              refine hgen.trans (mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd (by norm_num)) ?_
                (add_nonneg (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))
                  (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))) (by positivity))
              exact add_le_add (mul_le_mul hE1_d0 hSw1_bd (aY.jR.oX _ _) (by positivity))
                (mul_le_mul (g5_jW_le N Y hP2N_le) hE1_d0 (aY.jR.oX _ _) (by positivity))
        _ = 24 * (d0 / 32768) * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * lamStar ^ 2 := by ring
        _ = (24 * d0 / 32768) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by rw [hsqN]; ring
        _ ≤ (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
              have : 24 * d0 / 32768 ≤ d0 / 1024 := by linarith only [hd0]
              gcongr
    have he2 : ‖aY.adw.DN N Y P₂ m -
        aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m * (CX.l6 N Y m : ℂ)‖ ≤
        (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
      have hmt := hMT N Y P₂ m hP2_ge1_nat (by nlinarith [hP2_ge1_nat]) hm0 he hm_hi
      have hpow : (N : ℝ) ^ (θ₁ / 5) / (N : ℝ) ^ (2 * θ₁) ≤ (N : ℝ) ^ (-(13 * θ₁ / 10)) := by
        rw [← Real.rpow_sub hN0]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc
        _ ≤ C_MT * (2 * kG.singular m) * (N : ℝ) ^ (θ₁ / 5) * (N : ℝ) / ((N : ℝ) ^ (2 * θ₁) / Real.sqrt 2) := by
              apply hmt.trans (div_le_div₀ (by positivity) _ (by positivity) hP2_root)
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd hC_MT.le)
                hm_pow (by positivity) (by positivity)) hN0.le
        _ = 2 * Real.sqrt 2 * C_MT * ((N : ℝ) ^ (θ₁ / 5) / (N : ℝ) ^ (2 * θ₁)) * kG.singular m * (N : ℝ) := by
              rw [div_div_eq_mul_div]; ring
        _ ≤ K_13 * (N : ℝ) ^ (-(13 * θ₁ / 10)) * kG.singular m * (N : ℝ) := by
              have hk : 2 * Real.sqrt 2 * C_MT ≤ K_13 := by
                have hc : 0 ≤ Real.sqrt 2 * C_DN := by positivity
                dsimp [K_13]; linarith only [hc]
              gcongr
        _ ≤ ((d0 / 1024) * lamStar ^ 2) * kG.singular m * (N : ℝ) := by gcongr
        _ = (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
    have hadd := norm_add_le
      (gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) - aY.adw.DN N Y P₂ m)
      (aY.adw.DN N Y P₂ m - aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m * (CX.l6 N Y m : ℂ))
    rw [sub_add_sub_cancel] at hadd
    exact hadd.trans (by linarith only [he1, he2])
  have h1c_err : ‖gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) χ₁.character -
      (-(aY.qL.series (1 : DirichletCharacter ℂ 1) χ₁.character m * I_1_beta N Y β₁ m))‖ ≤
      (8 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    let M₂ : ℝ → ℂ := fun t => -J_beta N Y β₁ t
    have hM₂ : Continuous M₂ := (continuous_J_beta N Y β₁).neg
    have hdiff2 : (fun t => S_w_char F χ₁.character t - M₂ t) = E_ex N Y χ₁ β₁ := by
      ext t; dsimp [M₂, E_ex, F]; ring
    have hgen := gT_w_gen_sub_le F N P₂ m (by omega) hm0 he
      (1 : DirichletCharacter ℂ 1) χ₁.character isPrimitive_one_level_one χ₁.primitive (CX.jW N Y) M₂ (CX.NV N Y) hM₂
    have hlcm : Nat.lcm 1 χ₁.modulus = χ₁.modulus := Nat.lcm_one_left χ₁.modulus
    have hh1 : (P₂ : ℝ) / ((Nat.lcm 1 χ₁.modulus : ℝ) * N) ≤ (P₂ : ℝ) / (N : ℝ) := by
      rw [hlcm]
      exact div_le_div_of_nonneg_left hP2_pos.le hN0 (le_mul_of_one_le_left hN0.le (by exact_mod_cast χ₁.positive))
    have hdiff1_eq : (fun t => S_w_char F (1 : DirichletCharacter ℂ 1) t - CX.jW N Y t) = E1_w N Y := by
      ext t; simp [S_w_char_one_eq, E1_w, F]
    have hg1 : aY.jR.g5 (fun t => S_w_char F (1 : DirichletCharacter ℂ 1) t - CX.jW N Y t)
        ((P₂ : ℝ) / ((Nat.lcm 1 χ₁.modulus : ℝ) * N)) ≤
        (d0 / 32768) * lamStar ^ 2 * Real.sqrt (N : ℝ) := by
      rw [hdiff1_eq]; exact (aY.jR.DB (continuous_E1_w N Y) hh1).trans hE1_d0
    have hg2 : aY.jR.g5 (S_w_char F χ₁.character)
        ((P₂ : ℝ) / ((Nat.lcm 1 χ₁.modulus : ℝ) * N)) ≤ 2 * Real.sqrt (N : ℝ) := by
      rw [hlcm]; exact hSwχ₁_bd
    have hg3 : aY.jR.g5 (CX.jW N Y) ((P₂ : ℝ) / ((Nat.lcm 1 χ₁.modulus : ℝ) * N)) ≤ Real.sqrt (N : ℝ) :=
      (aY.jR.DB (CX.NV N Y) hh1).trans (g5_jW_le N Y hP2N_le)
    have hg4 : aY.jR.g5 (fun t => S_w_char F χ₁.character t - M₂ t)
        ((P₂ : ℝ) / ((Nat.lcm 1 χ₁.modulus : ℝ) * N)) ≤
        (C_Ex * δ_B + d0 / 65536) * lamStar ^ 2 * Real.sqrt (N : ℝ) := by
      rw [hdiff2, hlcm]; exact hE_ex_g5_err
    have he1 : ‖gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) χ₁.character -
        ∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient (1 : DirichletCharacter ℂ 1) χ₁.character m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            CX.jW N Y t * M₂ t * dS (-(m : ℝ) * t)‖ ≤
        (8 * C_Ex * δ_B + d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hN0.le
      calc
        _ ≤ 4 * (2 * kG.singular m) *
              (((d0 / 32768) * lamStar ^ 2 * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) +
                Real.sqrt (N : ℝ) * ((C_Ex * δ_B + d0 / 65536) * lamStar ^ 2 * Real.sqrt (N : ℝ))) := by
              refine hgen.trans (mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd (by norm_num)) ?_
                (add_nonneg (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))
                  (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))) (by positivity))
              exact add_le_add (mul_le_mul hg1 hg2 (aY.jR.oX _ _) (by positivity))
                (mul_le_mul hg3 hg4 (aY.jR.oX _ _) (by positivity))
        _ = (8 * C_Ex * δ_B + 40 * d0 / 65536) * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
              lamStar ^ 2 := by ring
        _ = (8 * C_Ex * δ_B + 40 * d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by rw [hsqN]
        _ ≤ (8 * C_Ex * δ_B + d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
              have : 40 * d0 / 65536 ≤ d0 / 1024 := by linarith only [hd0]
              gcongr
    have he2 : ‖(∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient (1 : DirichletCharacter ℂ 1) χ₁.character m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            CX.jW N Y t * M₂ t * dS (-(m : ℝ) * t)) -
        (-(aY.qL.series (1 : DirichletCharacter ℂ 1) χ₁.character m * I_1_beta N Y β₁ m))‖ ≤
        (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
      have hdn := hDN (1 : DirichletCharacter ℂ 1) χ₁.character isPrimitive_one_level_one χ₁.primitive
        (CX.jW N Y) M₂ (-I_1_beta N Y β₁ m) N P₂ m hP2_ge1_nat (by nlinarith [hP2_ge1_nat]) hm0 he hm_hi
        (by rw [norm_neg]; exact norm_I_1_beta_le N Y hβ_hi.le m hm_hi)
        (fun h hh hh1 => by
          have hint : (∫ t in Set.Icc (-h) h, CX.jW N Y t * M₂ t * dS (-(m : ℝ) * t)) =
              -(∫ t in Set.Icc (-h) h, CX.jW N Y t * J_beta N Y β₁ t * dS (-(m : ℝ) * t)) := by
            simp only [M₂, mul_neg, neg_mul, integral_neg]
          rw [hint, neg_sub_neg, norm_sub_rev]
          exact norm_int_J1_Jbeta_sub_le N Y m hβ_hi.le hh hh1)
      have hq_sqrt : ((Nat.lcm 1 χ₁.modulus : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (θ₁ / 2) := by
        rw [hlcm]
        calc
          (χ₁.modulus : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ θ₁) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hq₁_N (by norm_num)
          _ = (N : ℝ) ^ (θ₁ / 2) := by rw [← Real.rpow_mul hN0.le]; congr 1; ring
      have hpow : (N : ℝ) ^ (θ₁ / 2) * (N : ℝ) ^ (θ₁ / 5) / (N : ℝ) ^ (2 * θ₁) =
          (N : ℝ) ^ (-(13 * θ₁ / 10)) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_sub hN0]; congr 1; ring
      calc
        _ = ‖(∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient (1 : DirichletCharacter ℂ 1) χ₁.character m q *
              ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
                CX.jW N Y t * M₂ t * dS (-(m : ℝ) * t)) -
            aY.qL.series (1 : DirichletCharacter ℂ 1) χ₁.character m * (-I_1_beta N Y β₁ m)‖ := by rw [mul_neg]
        _ ≤ C_DN * ((Nat.lcm 1 χ₁.modulus : ℕ) : ℝ) ^ (1 / 2 : ℝ) * aY.d5.c8 m * (m : ℝ) ^ (θ₁ / 5) *
              (N : ℝ) / (P₂ : ℝ) ^ (1 / 2 : ℝ) := hdn
        _ ≤ C_DN * (N : ℝ) ^ (θ₁ / 2) * (2 * kG.singular m) * (N : ℝ) ^ (θ₁ / 5) * (N : ℝ) /
              ((N : ℝ) ^ (2 * θ₁) / Real.sqrt 2) := by
              apply div_le_div₀ (by positivity) _ (by positivity) hP2_root
              have hc8_nn : 0 ≤ aY.d5.c8 m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hq_sqrt hC_DN.le)
                hc8_bd hc8_nn (by positivity)) hm_pow (by positivity) (by positivity)) hN0.le
        _ = 2 * Real.sqrt 2 * C_DN * ((N : ℝ) ^ (θ₁ / 2) * (N : ℝ) ^ (θ₁ / 5) / (N : ℝ) ^ (2 * θ₁)) *
              kG.singular m * (N : ℝ) := by rw [div_div_eq_mul_div]; ring
        _ ≤ K_13 * (N : ℝ) ^ (-(13 * θ₁ / 10)) * kG.singular m * (N : ℝ) := by
              rw [hpow]
              have hk : 2 * Real.sqrt 2 * C_DN ≤ K_13 := by
                have hc1 : 0 ≤ Real.sqrt 2 * C_MT := by positivity
                have hc2 : 0 ≤ Real.sqrt 2 * C_DN := by positivity
                dsimp [K_13]; linarith only [hc1, hc2]
              gcongr
        _ ≤ (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
              calc
                _ ≤ ((d0 / 1024) * lamStar ^ 2) * kG.singular m * (N : ℝ) := by gcongr
                _ = _ := by ring
    have htri := norm_add_le
      (gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) χ₁.character -
        ∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient (1 : DirichletCharacter ℂ 1) χ₁.character m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            CX.jW N Y t * M₂ t * dS (-(m : ℝ) * t))
      ((∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient (1 : DirichletCharacter ℂ 1) χ₁.character m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            CX.jW N Y t * M₂ t * dS (-(m : ℝ) * t)) -
        (-(aY.qL.series (1 : DirichletCharacter ℂ 1) χ₁.character m * I_1_beta N Y β₁ m)))
    rw [sub_add_sub_cancel] at htri
    calc
      _ ≤ (8 * C_Ex * δ_B + d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
            (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := htri.trans (add_le_add he1 he2)
      _ = (8 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
  have hc1_err : ‖gT_w F N P₂ m χ₁.character (1 : DirichletCharacter ℂ 1) -
      (-(aY.qL.series χ₁.character (1 : DirichletCharacter ℂ 1) m * I_1_beta N Y β₁ m))‖ ≤
      (16 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    let M₁ : ℝ → ℂ := fun t => -J_beta N Y β₁ t
    have hM₁ : Continuous M₁ := (continuous_J_beta N Y β₁).neg
    have hdiff1 : (fun t => S_w_char F χ₁.character t - M₁ t) = E_ex N Y χ₁ β₁ := by
      ext t; dsimp [M₁, E_ex, F]; ring
    have hgen := gT_w_gen_sub_le F N P₂ m (by omega) hm0 he
      χ₁.character (1 : DirichletCharacter ℂ 1) χ₁.primitive isPrimitive_one_level_one M₁ (CX.jW N Y) hM₁ (CX.NV N Y)
    have hlcm : Nat.lcm χ₁.modulus 1 = χ₁.modulus := Nat.lcm_one_right χ₁.modulus
    have hh1 : (P₂ : ℝ) / ((Nat.lcm χ₁.modulus 1 : ℝ) * N) ≤ (P₂ : ℝ) / (N : ℝ) := by
      rw [hlcm]
      exact div_le_div_of_nonneg_left hP2_pos.le hN0 (le_mul_of_one_le_left hN0.le (by exact_mod_cast χ₁.positive))
    have hdiff2_eq : (fun t => S_w_char F (1 : DirichletCharacter ℂ 1) t - CX.jW N Y t) = E1_w N Y := by
      ext t; simp [S_w_char_one_eq, E1_w, F]
    have hg1 : aY.jR.g5 (fun t => S_w_char F χ₁.character t - M₁ t)
        ((P₂ : ℝ) / ((Nat.lcm χ₁.modulus 1 : ℝ) * N)) ≤
        (C_Ex * δ_B + d0 / 65536) * lamStar ^ 2 * Real.sqrt (N : ℝ) := by
      rw [hdiff1, hlcm]; exact hE_ex_g5_err
    have hg2 : aY.jR.g5 (S_w_char F (1 : DirichletCharacter ℂ 1))
        ((P₂ : ℝ) / ((Nat.lcm χ₁.modulus 1 : ℝ) * N)) ≤ 2 * Real.sqrt (N : ℝ) :=
      (aY.jR.DB (continuous_S_w_char F (1 : DirichletCharacter ℂ 1)) hh1).trans hSw1_bd
    have hg3 : aY.jR.g5 M₁ ((P₂ : ℝ) / ((Nat.lcm χ₁.modulus 1 : ℝ) * N)) ≤ Real.sqrt (N : ℝ) := by
      rw [hlcm]
      change aY.jR.g5 (fun t => -J_beta N Y β₁ t) ((P₂ : ℝ) / ((χ₁.modulus : ℝ) * N)) ≤ Real.sqrt (N : ℝ)
      rw [g5_neg]; exact g5_J_beta_le N Y hβ_hi.le hP2qN_le
    have hg4 : aY.jR.g5 (fun t => S_w_char F (1 : DirichletCharacter ℂ 1) t - CX.jW N Y t)
        ((P₂ : ℝ) / ((Nat.lcm χ₁.modulus 1 : ℝ) * N)) ≤
        (d0 / 32768) * lamStar ^ 2 * Real.sqrt (N : ℝ) := by
      rw [hdiff2_eq]; exact (aY.jR.DB (continuous_E1_w N Y) hh1).trans hE1_d0
    have he1 : ‖gT_w F N P₂ m χ₁.character (1 : DirichletCharacter ℂ 1) -
        ∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character (1 : DirichletCharacter ℂ 1) m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            M₁ t * CX.jW N Y t * dS (-(m : ℝ) * t)‖ ≤
        (16 * C_Ex * δ_B + d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hN0.le
      calc
        _ ≤ 4 * (2 * kG.singular m) *
              (((C_Ex * δ_B + d0 / 65536) * lamStar ^ 2 * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) +
                Real.sqrt (N : ℝ) * ((d0 / 32768) * lamStar ^ 2 * Real.sqrt (N : ℝ))) := by
              refine hgen.trans (mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd (by norm_num)) ?_
                (add_nonneg (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))
                  (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))) (by positivity))
              exact add_le_add (mul_le_mul hg1 hg2 (aY.jR.oX _ _) (by positivity))
                (mul_le_mul hg3 hg4 (aY.jR.oX _ _) (by positivity))
        _ = (16 * C_Ex * δ_B + 32 * d0 / 65536) * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
              lamStar ^ 2 := by ring
        _ = (16 * C_Ex * δ_B + 32 * d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by rw [hsqN]
        _ ≤ (16 * C_Ex * δ_B + d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
              have : 32 * d0 / 65536 ≤ d0 / 1024 := by linarith only [hd0]
              gcongr
    have he2 : ‖(∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character (1 : DirichletCharacter ℂ 1) m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            M₁ t * CX.jW N Y t * dS (-(m : ℝ) * t)) -
        (-(aY.qL.series χ₁.character (1 : DirichletCharacter ℂ 1) m * I_1_beta N Y β₁ m))‖ ≤
        (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
      have hdn := hDN χ₁.character (1 : DirichletCharacter ℂ 1) χ₁.primitive isPrimitive_one_level_one
        M₁ (CX.jW N Y) (-I_1_beta N Y β₁ m) N P₂ m hP2_ge1_nat (by nlinarith [hP2_ge1_nat]) hm0 he hm_hi
        (by rw [norm_neg]; exact norm_I_1_beta_le N Y hβ_hi.le m hm_hi)
        (fun h hh hh1 => by
          have hint : (∫ t in Set.Icc (-h) h, M₁ t * CX.jW N Y t * dS (-(m : ℝ) * t)) =
              -(∫ t in Set.Icc (-h) h, CX.jW N Y t * J_beta N Y β₁ t * dS (-(m : ℝ) * t)) := by
            rw [← integral_neg]
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
            dsimp [M₁]; ring
          rw [hint, neg_sub_neg, norm_sub_rev]
          exact norm_int_J1_Jbeta_sub_le N Y m hβ_hi.le hh hh1)
      have hq_sqrt : ((Nat.lcm χ₁.modulus 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (θ₁ / 2) := by
        rw [hlcm]
        calc
          (χ₁.modulus : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ θ₁) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hq₁_N (by norm_num)
          _ = (N : ℝ) ^ (θ₁ / 2) := by rw [← Real.rpow_mul hN0.le]; congr 1; ring
      have hpow : (N : ℝ) ^ (θ₁ / 2) * (N : ℝ) ^ (θ₁ / 5) / (N : ℝ) ^ (2 * θ₁) =
          (N : ℝ) ^ (-(13 * θ₁ / 10)) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_sub hN0]; congr 1; ring
      calc
        _ = ‖(∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character (1 : DirichletCharacter ℂ 1) m q *
              ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
                M₁ t * CX.jW N Y t * dS (-(m : ℝ) * t)) -
            aY.qL.series χ₁.character (1 : DirichletCharacter ℂ 1) m * (-I_1_beta N Y β₁ m)‖ := by rw [mul_neg]
        _ ≤ C_DN * ((Nat.lcm χ₁.modulus 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * aY.d5.c8 m * (m : ℝ) ^ (θ₁ / 5) *
              (N : ℝ) / (P₂ : ℝ) ^ (1 / 2 : ℝ) := hdn
        _ ≤ C_DN * (N : ℝ) ^ (θ₁ / 2) * (2 * kG.singular m) * (N : ℝ) ^ (θ₁ / 5) * (N : ℝ) /
              ((N : ℝ) ^ (2 * θ₁) / Real.sqrt 2) := by
              apply div_le_div₀ (by positivity) _ (by positivity) hP2_root
              have hc8_nn : 0 ≤ aY.d5.c8 m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hq_sqrt hC_DN.le)
                hc8_bd hc8_nn (by positivity)) hm_pow (by positivity) (by positivity)) hN0.le
        _ = 2 * Real.sqrt 2 * C_DN * ((N : ℝ) ^ (θ₁ / 2) * (N : ℝ) ^ (θ₁ / 5) / (N : ℝ) ^ (2 * θ₁)) *
              kG.singular m * (N : ℝ) := by rw [div_div_eq_mul_div]; ring
        _ ≤ K_13 * (N : ℝ) ^ (-(13 * θ₁ / 10)) * kG.singular m * (N : ℝ) := by
              rw [hpow]
              have hk : 2 * Real.sqrt 2 * C_DN ≤ K_13 := by
                have hc1 : 0 ≤ Real.sqrt 2 * C_MT := by positivity
                have hc2 : 0 ≤ Real.sqrt 2 * C_DN := by positivity
                dsimp [K_13]; linarith only [hc1, hc2]
              gcongr
        _ ≤ (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
              calc
                _ ≤ ((d0 / 1024) * lamStar ^ 2) * kG.singular m * (N : ℝ) := by gcongr
                _ = _ := by ring
    have htri := norm_add_le
      (gT_w F N P₂ m χ₁.character (1 : DirichletCharacter ℂ 1) -
        ∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character (1 : DirichletCharacter ℂ 1) m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            M₁ t * CX.jW N Y t * dS (-(m : ℝ) * t))
      ((∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character (1 : DirichletCharacter ℂ 1) m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            M₁ t * CX.jW N Y t * dS (-(m : ℝ) * t)) -
        (-(aY.qL.series χ₁.character (1 : DirichletCharacter ℂ 1) m * I_1_beta N Y β₁ m)))
    rw [sub_add_sub_cancel] at htri
    calc
      _ ≤ (16 * C_Ex * δ_B + d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
            (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := htri.trans (add_le_add he1 he2)
      _ = (16 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
  have hcc_err : ‖gT_w F N P₂ m χ₁.character χ₁.character -
      aY.qL.series χ₁.character χ₁.character m * I_beta_beta N Y β₁ m‖ ≤
      (24 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    let M : ℝ → ℂ := fun t => -J_beta N Y β₁ t
    have hM : Continuous M := (continuous_J_beta N Y β₁).neg
    have hdiff : (fun t => S_w_char F χ₁.character t - M t) = E_ex N Y χ₁ β₁ := by
      ext t; dsimp [M, E_ex, F]; ring
    have hgen := gT_w_gen_sub_le F N P₂ m (by omega) hm0 he
      χ₁.character χ₁.character χ₁.primitive χ₁.primitive M M hM hM
    simp only [Nat.lcm_self, hdiff] at hgen
    have hgM : aY.jR.g5 M ((P₂ : ℝ) / ((χ₁.modulus : ℝ) * N)) ≤ Real.sqrt (N : ℝ) := by
      change aY.jR.g5 (fun t => -J_beta N Y β₁ t) ((P₂ : ℝ) / ((χ₁.modulus : ℝ) * N)) ≤ Real.sqrt (N : ℝ)
      rw [g5_neg]; exact g5_J_beta_le N Y hβ_hi.le hP2qN_le
    have he1 : ‖gT_w F N P₂ m χ₁.character χ₁.character -
        ∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character χ₁.character m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            M t * M t * dS (-(m : ℝ) * t)‖ ≤
        (24 * C_Ex * δ_B + d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hN0.le
      calc
        _ ≤ 4 * (2 * kG.singular m) *
              (((C_Ex * δ_B + d0 / 65536) * lamStar ^ 2 * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) +
                Real.sqrt (N : ℝ) * ((C_Ex * δ_B + d0 / 65536) * lamStar ^ 2 * Real.sqrt (N : ℝ))) := by
              refine hgen.trans (mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd (by norm_num)) ?_
                (add_nonneg (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))
                  (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))) (by positivity))
              exact add_le_add (mul_le_mul hE_ex_g5_err hSwχ₁_bd (aY.jR.oX _ _) (by positivity))
                (mul_le_mul hgM hE_ex_g5_err (aY.jR.oX _ _) (by positivity))
        _ = (24 * C_Ex * δ_B + 24 * d0 / 65536) * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
              lamStar ^ 2 := by ring
        _ = (24 * C_Ex * δ_B + 24 * d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by rw [hsqN]
        _ ≤ (24 * C_Ex * δ_B + d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
              have : 24 * d0 / 65536 ≤ d0 / 1024 := by linarith only [hd0]
              gcongr
    have he2 : ‖(∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character χ₁.character m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            M t * M t * dS (-(m : ℝ) * t)) -
        aY.qL.series χ₁.character χ₁.character m * I_beta_beta N Y β₁ m‖ ≤
        (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
      have hdn := hDN χ₁.character χ₁.character χ₁.primitive χ₁.primitive
        M M (I_beta_beta N Y β₁ m) N P₂ m hP2_ge1_nat (by nlinarith [hP2_ge1_nat]) hm0 he hm_hi
        (norm_I_beta_beta_le N Y hβ_hi.le m hm_hi)
        (fun h hh hh1 => by
          have hint : (∫ t in Set.Icc (-h) h, M t * M t * dS (-(m : ℝ) * t)) =
              ∫ t in Set.Icc (-h) h, J_beta N Y β₁ t ^ 2 * dS (-(m : ℝ) * t) := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
            dsimp [M]; ring
          rw [hint]
          exact norm_int_Jbeta_sq_sub_le N Y m hβ_hi.le hh hh1)
      have hq_sqrt : ((Nat.lcm χ₁.modulus χ₁.modulus : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (θ₁ / 2) := by
        rw [Nat.lcm_self]
        calc
          (χ₁.modulus : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ θ₁) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hq₁_N (by norm_num)
          _ = (N : ℝ) ^ (θ₁ / 2) := by rw [← Real.rpow_mul hN0.le]; congr 1; ring
      have hpow : (N : ℝ) ^ (θ₁ / 2) * (N : ℝ) ^ (θ₁ / 5) / (N : ℝ) ^ (2 * θ₁) =
          (N : ℝ) ^ (-(13 * θ₁ / 10)) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_sub hN0]; congr 1; ring
      calc
        _ ≤ C_DN * ((Nat.lcm χ₁.modulus χ₁.modulus : ℕ) : ℝ) ^ (1 / 2 : ℝ) * aY.d5.c8 m * (m : ℝ) ^ (θ₁ / 5) *
              (N : ℝ) / (P₂ : ℝ) ^ (1 / 2 : ℝ) := hdn
        _ ≤ C_DN * (N : ℝ) ^ (θ₁ / 2) * (2 * kG.singular m) * (N : ℝ) ^ (θ₁ / 5) * (N : ℝ) /
              ((N : ℝ) ^ (2 * θ₁) / Real.sqrt 2) := by
              apply div_le_div₀ (by positivity) _ (by positivity) hP2_root
              have hc8_nn : 0 ≤ aY.d5.c8 m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hq_sqrt hC_DN.le)
                hc8_bd hc8_nn (by positivity)) hm_pow (by positivity) (by positivity)) hN0.le
        _ = 2 * Real.sqrt 2 * C_DN * ((N : ℝ) ^ (θ₁ / 2) * (N : ℝ) ^ (θ₁ / 5) / (N : ℝ) ^ (2 * θ₁)) *
              kG.singular m * (N : ℝ) := by rw [div_div_eq_mul_div]; ring
        _ ≤ K_13 * (N : ℝ) ^ (-(13 * θ₁ / 10)) * kG.singular m * (N : ℝ) := by
              rw [hpow]
              have hk : 2 * Real.sqrt 2 * C_DN ≤ K_13 := by dsimp [K_13]; nlinarith [hC_MT, hC_DN]
              gcongr
        _ ≤ (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
              calc
                _ ≤ ((d0 / 1024) * lamStar ^ 2) * kG.singular m * (N : ℝ) := by gcongr
                _ = _ := by ring
    have htri := norm_add_le
      (gT_w F N P₂ m χ₁.character χ₁.character - ∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character χ₁.character m q *
        ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
          M t * M t * dS (-(m : ℝ) * t))
      ((∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character χ₁.character m q *
        ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
          M t * M t * dS (-(m : ℝ) * t)) -
        aY.qL.series χ₁.character χ₁.character m * I_beta_beta N Y β₁ m)
    rw [show (gT_w F N P₂ m χ₁.character χ₁.character - ∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character χ₁.character m q *
        ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
          M t * M t * dS (-(m : ℝ) * t)) +
        ((∑ q ∈ Finset.Icc 1 P₂, aY.jZ.coefficient χ₁.character χ₁.character m q *
          ∫ t in Set.Icc (-((P₂ : ℝ) / ((q : ℝ) * N))) ((P₂ : ℝ) / ((q : ℝ) * N)),
            M t * M t * dS (-(m : ℝ) * t)) -
          aY.qL.series χ₁.character χ₁.character m * I_beta_beta N Y β₁ m) =
        gT_w F N P₂ m χ₁.character χ₁.character -
          aY.qL.series χ₁.character χ₁.character m * I_beta_beta N Y β₁ m by ring] at htri
    calc
      _ ≤ (24 * C_Ex * δ_B + d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
            (d0 / 1024) * kG.singular m * (N : ℝ) * lamStar ^ 2 := htri.trans (add_le_add he1 he2)
      _ = (24 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
  -- Step B3: Remaining 5 sums over `R := (aY.jR.sK P₂).erase χ₁`
  let R := (aY.jR.sK P₂).erase χ₁
  have hR_mod : ∀ ψ ∈ R, (ψ.modulus : ℝ) ≤ P₂ := fun ψ hψ =>
    by exact_mod_cast aY.jR.awb (Finset.mem_erase.mp hψ).2
  have hpe_sum_w : (∑ ψ ∈ R, (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.primeError N P₂ ψ) ≤
      ((d0 / 65536) / M_pe) * lamStar ^ 2 := by
    have h1 := sum_primeError_weighted_le hN1 hP2_ge1 R hR_mod
    have hp23 : (P₂ : ℝ) ^ 2 ≤ (P₂ : ℝ) ^ 3 := by nlinarith only [hP2_ge1]
    have h2 : (P₂ : ℝ) ^ 2 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
        (P₂ : ℝ) ^ 3 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp23 (Real.rpow_nonneg hN0.le _)) (by positivity)
    have hm' : ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2 ≤ ((d0 / 65536) / M_pe) * lamStar ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_right _ _) hM_pe.le) (sq_nonneg _)
    exact (h1.trans h2).trans (hpe3_bd.trans hm')
  have hpe_sum : (∑ ψ ∈ R, aY.iw.primeError N P₂ ψ) ≤ ((d0 / 65536) / M_pe) * lamStar ^ 2 := by
    have h1 := sum_primeError_le hN1 hP2_ge1 R hR_mod
    have hp23 : (P₂ : ℝ) ^ 2 ≤ (P₂ : ℝ) ^ 3 := by nlinarith only [hP2_ge1]
    have h2 : (P₂ : ℝ) ^ 2 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
        (P₂ : ℝ) ^ 3 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp23 (Real.rpow_nonneg hN0.le _)) (by positivity)
    have hm' : ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2 ≤ ((d0 / 65536) / M_pe) * lamStar ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_right _ _) hM_pe.le) (sq_nonneg _)
    exact (h1.trans h2).trans (hpe3_bd.trans hm')
  have hc4_M : 4 * aY.jR.rJ * C_Sw / M_pe ≤ 1 := by
    have h64 : 4 * aY.jR.rJ * C_Sw ≤ M_pe := by
      have h1 : 0 ≤ 60 * (aY.jR.rJ * C_Sw) := by positivity
      have h2 : 0 ≤ 64 * (1 + C_E1 + C_Ex + aY.jR.rJ * C_Sw ^ 2) := by positivity
      dsimp [M_pe]; nlinarith only [hrJ, hC_Sw, h1, h2]
    exact (div_le_one hM_pe).mpr h64
  have hSwψ_g5 : ∀ ψ ∈ R, aY.jR.g5 (S_w_char F ψ.character) ((P₂ : ℝ) / ((ψ.modulus : ℝ) * N)) ≤
      C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ) := fun ψ hψ =>
    hSw ψ N Y P₂ hN2 hlog_ge1 hY4 hYN hKY hP2_ge1 (hR_mod ψ hψ) hP2_leN
  have hSwψ_g5_lcm1 : ∀ ψ ∈ R, aY.jR.g5 (S_w_char F ψ.character) ((P₂ : ℝ) / ((Nat.lcm 1 ψ.modulus : ℝ) * N)) ≤
      C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ) := fun ψ hψ => by
    rw [Nat.lcm_one_left]; exact hSwψ_g5 ψ hψ
  have hSwψ_g5_lcmχ₁ : ∀ ψ ∈ R, aY.jR.g5 (S_w_char F ψ.character)
      ((P₂ : ℝ) / ((Nat.lcm χ₁.modulus ψ.modulus : ℝ) * N)) ≤
      C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ) := fun ψ hψ => by
    letI : NeZero ψ.modulus := ⟨ψ.positive.ne'⟩
    have hh : (P₂ : ℝ) / ((Nat.lcm χ₁.modulus ψ.modulus : ℝ) * N) ≤ (P₂ : ℝ) / ((ψ.modulus : ℝ) * N) := by
      apply div_le_div_of_nonneg_left hP2_pos.le (mul_pos (by exact_mod_cast ψ.positive) hN0)
      apply mul_le_mul_of_nonneg_right _ hN0.le
      exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos χ₁.positive ψ.positive) (Nat.dvd_lcm_right _ _)
    exact (aY.jR.DB (continuous_S_w_char F ψ.character) hh).trans (hSwψ_g5 ψ hψ)
  have hrem_1_rest : ‖∑ ψ ∈ R, gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) ψ.character‖ ≤
      (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hN0.le
    calc
      ‖∑ ψ ∈ R, gT_w F N P₂ m 1 ψ.character‖
          ≤ ∑ ψ ∈ R, ‖gT_w F N P₂ m 1 ψ.character‖ := norm_sum_le _ _
      _ ≤ ∑ ψ ∈ R, aY.jR.rJ * (2 * kG.singular m) * (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) *
            ((2 * Real.sqrt (N : ℝ)) * (C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ))) := by
            apply Finset.sum_le_sum; intro ψ hψ
            letI : NeZero ψ.modulus := ⟨ψ.positive.ne'⟩
            have hng := norm_gT_w_le F N P₂ m (by omega) hm0 he
              (1 : DirichletCharacter ℂ 1) ψ.character isPrimitive_one_level_one ψ.primitive
            have hoF : aY.iw.oF m 1 ψ.modulus ≤ (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) :=
              (oF_le_bY m 1 ψ.modulus).trans (bY_one_right ψ.modulus ψ.positive ▸ le_rfl)
            have hh1 : (P₂ : ℝ) / ((Nat.lcm 1 ψ.modulus : ℝ) * N) ≤ (P₂ : ℝ) / (N : ℝ) := by
              rw [Nat.lcm_one_left]
              exact div_le_div_of_nonneg_left hP2_pos.le hN0 (le_mul_of_one_le_left hN0.le (by exact_mod_cast ψ.positive))
            have hg1 : aY.jR.g5 (S_w_char F 1) ((P₂ : ℝ) / ((Nat.lcm 1 ψ.modulus : ℝ) * N)) ≤ 2 * Real.sqrt (N : ℝ) :=
              (aY.jR.DB (continuous_S_w_char F 1) hh1).trans hSw1_bd
            exact hng.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd hrJ.le)
              hoF (aY.iw.aOd m 1 ψ.modulus) (by positivity))
              (mul_le_mul hg1 (hSwψ_g5_lcm1 ψ hψ) (aY.jR.oX _ _) (by positivity))
              (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _)) (by positivity))
      _ = 4 * aY.jR.rJ * C_Sw * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
            ((∑ ψ ∈ R, (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₂ ψ) +
              (∑ ψ ∈ R, (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.primeError N P₂ ψ)) := by
            have hterm : ∀ ψ ∈ R,
                aY.jR.rJ * (2 * kG.singular m) * (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) *
                  ((2 * Real.sqrt (N : ℝ)) * (C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ))) =
                4 * aY.jR.rJ * C_Sw * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                  ((ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.f7 N P₂ ψ +
                    (ψ.modulus : ℝ) ^ (1 / 1000000 - 1 : ℝ) * aY.iw.primeError N P₂ ψ) := fun ψ _ => by ring
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 4 * aY.jR.rJ * C_Sw * kG.singular m * (N : ℝ) *
            (δ_B * lamStar ^ 2 + ((d0 / 65536) / M_pe) * lamStar ^ 2) := by
            rw [hsqN]; refine mul_le_mul_of_nonneg_left (add_le_add hrest_w hpe_sum_w) (by positivity)
      _ = 4 * aY.jR.rJ * C_Sw * δ_B * kG.singular m * (N : ℝ) * lamStar ^ 2 +
            (4 * aY.jR.rJ * C_Sw / M_pe) * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
      _ ≤ (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
            have h2 : (4 * aY.jR.rJ * C_Sw / M_pe) * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 ≤
                1 * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by gcongr
            calc
              4 * aY.jR.rJ * C_Sw * δ_B * kG.singular m * (N : ℝ) * lamStar ^ 2 +
                  (4 * aY.jR.rJ * C_Sw / M_pe) * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2
                  ≤ 4 * aY.jR.rJ * C_Sw * δ_B * kG.singular m * (N : ℝ) * lamStar ^ 2 +
                      1 * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := add_le_add le_rfl h2
              _ = (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
  have hrem_rest_1 : ‖∑ ψ ∈ R, gT_w F N P₂ m ψ.character (1 : DirichletCharacter ℂ 1)‖ ≤
      (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    have heq : (∑ ψ ∈ R, gT_w F N P₂ m ψ.character (1 : DirichletCharacter ℂ 1)) =
        ∑ ψ ∈ R, gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) ψ.character := by
      apply Finset.sum_congr rfl; intro ψ _; exact gT_w_symm F N P₂ m _ _
    rw [heq]; exact hrem_1_rest
  have hrem_χ₁_rest : ‖∑ ψ ∈ R, gT_w F N P₂ m χ₁.character ψ.character‖ ≤
      (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hN0.le
    calc
      ‖∑ ψ ∈ R, gT_w F N P₂ m χ₁.character ψ.character‖
          ≤ ∑ ψ ∈ R, ‖gT_w F N P₂ m χ₁.character ψ.character‖ := norm_sum_le _ _
      _ ≤ ∑ ψ ∈ R, aY.jR.rJ * (2 * kG.singular m) * aY.iw.bY χ₁.modulus ψ.modulus *
            ((2 * Real.sqrt (N : ℝ)) * (C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ))) := by
            apply Finset.sum_le_sum; intro ψ hψ
            letI : NeZero ψ.modulus := ⟨ψ.positive.ne'⟩
            have hng := norm_gT_w_le F N P₂ m (by omega) hm0 he
              χ₁.character ψ.character χ₁.primitive ψ.primitive
            have hh1 : (P₂ : ℝ) / ((Nat.lcm χ₁.modulus ψ.modulus : ℝ) * N) ≤ (P₂ : ℝ) / ((χ₁.modulus : ℝ) * N) := by
              apply div_le_div_of_nonneg_left hP2_pos.le (mul_pos (by exact_mod_cast χ₁.positive) hN0)
              apply mul_le_mul_of_nonneg_right _ hN0.le
              exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos χ₁.positive ψ.positive) (Nat.dvd_lcm_left _ _)
            have hg1 : aY.jR.g5 (S_w_char F χ₁.character)
                ((P₂ : ℝ) / ((Nat.lcm χ₁.modulus ψ.modulus : ℝ) * N)) ≤ 2 * Real.sqrt (N : ℝ) :=
              (aY.jR.DB (continuous_S_w_char F χ₁.character) hh1).trans hSwχ₁_bd
            have hbY_nn : 0 ≤ aY.iw.bY χ₁.modulus ψ.modulus := by unfold aY.iw.bY; positivity
            exact hng.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd hrJ.le)
              (oF_le_bY m χ₁.modulus ψ.modulus) (aY.iw.aOd m χ₁.modulus ψ.modulus)
              (mul_nonneg hrJ.le (mul_nonneg (by norm_num) hsing_pos.le)))
              (mul_le_mul hg1 (hSwψ_g5_lcmχ₁ ψ hψ) (aY.jR.oX _ _) (by positivity))
              (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))
              (mul_nonneg (mul_nonneg hrJ.le (mul_nonneg (by norm_num) hsing_pos.le)) hbY_nn))
      _ ≤ ∑ ψ ∈ R, 4 * aY.jR.rJ * C_Sw * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
            (aY.iw.bY χ₁.modulus ψ.modulus * aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ) := by
            apply Finset.sum_le_sum; intro ψ _
            have hb1 : aY.iw.bY χ₁.modulus ψ.modulus * aY.iw.primeError N P₂ ψ ≤ aY.iw.primeError N P₂ ψ :=
              mul_le_of_le_one_left (aY.iw.Yk hN1 hP2_pos.le ψ) (bY_le_one _ _)
            have heq : aY.jR.rJ * (2 * kG.singular m) * aY.iw.bY χ₁.modulus ψ.modulus *
                  ((2 * Real.sqrt (N : ℝ)) * (C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ))) =
                4 * aY.jR.rJ * C_Sw * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                  (aY.iw.bY χ₁.modulus ψ.modulus * aY.iw.f7 N P₂ ψ +
                    aY.iw.bY χ₁.modulus ψ.modulus * aY.iw.primeError N P₂ ψ) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb1) (by positivity)
      _ = 4 * aY.jR.rJ * C_Sw * kG.singular m * (N : ℝ) *
            ((∑ ψ ∈ R, aY.iw.bY χ₁.modulus ψ.modulus * aY.iw.f7 N P₂ ψ) +
              (∑ ψ ∈ R, aY.iw.primeError N P₂ ψ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, hsqN]
      _ ≤ 4 * aY.jR.rJ * C_Sw * kG.singular m * (N : ℝ) *
            (δ_B * lamStar ^ 2 + ((d0 / 65536) / M_pe) * lamStar ^ 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hχ_rest hpe_sum) (by positivity)
      _ = 4 * aY.jR.rJ * C_Sw * δ_B * kG.singular m * (N : ℝ) * lamStar ^ 2 +
            (4 * aY.jR.rJ * C_Sw / M_pe) * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
      _ ≤ (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
            have h2 : (4 * aY.jR.rJ * C_Sw / M_pe) * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 ≤
                1 * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by gcongr
            calc
              4 * aY.jR.rJ * C_Sw * δ_B * kG.singular m * (N : ℝ) * lamStar ^ 2 +
                  (4 * aY.jR.rJ * C_Sw / M_pe) * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2
                  ≤ 4 * aY.jR.rJ * C_Sw * δ_B * kG.singular m * (N : ℝ) * lamStar ^ 2 +
                      1 * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := add_le_add le_rfl h2
              _ = (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
  have hrem_rest_χ₁ : ‖∑ ψ ∈ R, gT_w F N P₂ m ψ.character χ₁.character‖ ≤
      (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    have heq : (∑ ψ ∈ R, gT_w F N P₂ m ψ.character χ₁.character) =
        ∑ ψ ∈ R, gT_w F N P₂ m χ₁.character ψ.character := by
      apply Finset.sum_congr rfl; intro ψ _; exact gT_w_symm F N P₂ m _ _
    rw [heq]; exact hrem_χ₁_rest
  have hrem_rest_rest : ‖∑ χ ∈ R, ∑ ψ ∈ R, gT_w F N P₂ m χ.character ψ.character‖ ≤
      (2 * aY.jR.rJ * C_Sw ^ 2 * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt hN0.le
    have hf7_R : (∑ χ ∈ R, aY.iw.f7 N P₂ χ) ≤ (P₂ : ℝ) := by
      have h1 := (sum_f7_le_P_mul hN0.le hP2_pos.le R hR_mod).trans
        (mul_le_mul_of_nonneg_left hrest_w hP2_pos.le)
      have h2 : δ_B * lamStar ^ 2 ≤ 1 := by
        calc
          δ_B * lamStar ^ 2 ≤ 1 * 1 := mul_le_mul hδ_1 hlams_sq_le1 (sq_nonneg _) zero_le_one
          _ = 1 := one_mul _
      exact h1.trans (mul_le_of_le_one_right hP2_pos.le h2)
    have hcross : (∑ χ ∈ R, ∑ ψ ∈ R, aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ * aY.iw.primeError N P₂ ψ) ≤
        ((d0 / 65536) / M_pe) * lamStar ^ 2 := by
      calc
        _ ≤ ∑ χ ∈ R, ∑ ψ ∈ R, aY.iw.f7 N P₂ χ * aY.iw.primeError N P₂ ψ := by
              apply Finset.sum_le_sum; intro χ _; apply Finset.sum_le_sum; intro ψ _
              exact mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_left (aY.iw.Nt hN0.le hP2_pos.le χ) (bY_le_one _ _))
                (aY.iw.Yk hN1 hP2_pos.le ψ)
        _ = (∑ χ ∈ R, aY.iw.f7 N P₂ χ) * (∑ ψ ∈ R, aY.iw.primeError N P₂ ψ) := by rw [Finset.sum_mul_sum]
        _ ≤ (P₂ : ℝ) * ((P₂ : ℝ) ^ 2 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
              mul_le_mul hf7_R (sum_primeError_le hN1 hP2_ge1 R hR_mod)
                (Finset.sum_nonneg fun _ _ => aY.iw.Yk hN1 hP2_pos.le _) hP2_pos.le
        _ = (P₂ : ℝ) ^ 3 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
        _ ≤ ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2 := hpe3_bd
        _ ≤ ((d0 / 65536) / M_pe) * lamStar ^ 2 := by gcongr; exact min_le_right _ _
    have hpe_le1 : (∑ ψ ∈ R, aY.iw.primeError N P₂ ψ) ≤ 1 := by
      have h1 : (∑ ψ ∈ R, aY.iw.primeError N P₂ ψ) ≤
          (P₂ : ℝ) ^ 3 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
        calc
          _ ≤ (P₂ : ℝ) ^ 2 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
                sum_primeError_le hN1 hP2_ge1 R hR_mod
          _ = 1 * ((P₂ : ℝ) ^ 2 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) := (one_mul _).symm
          _ ≤ (P₂ : ℝ) * ((P₂ : ℝ) ^ 2 * (N : ℝ) ^ (-2499 / 5000 : ℝ) * (Real.log (N : ℝ)) ^ 3) := by gcongr
          _ = _ := by ring
      have h2 : ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2 ≤ 1 := by
        have hm1 : min (1 / 4 : ℝ) (d0 / 65536) ≤ 1 / 4 := min_le_left _ _
        have hm2 : 1 / 4 ≤ M_pe := by
          have hr1 : 0 ≤ aY.jR.rJ * C_Sw := by positivity
          have hr2 : 0 ≤ aY.jR.rJ * C_Sw ^ 2 := by positivity
          dsimp [M_pe]; linarith only [hC_E1, hC_Ex, hr1, hr2]
        have hdM : min (1 / 4 : ℝ) (d0 / 65536) / M_pe ≤ 1 := (div_le_one hM_pe).mpr (hm1.trans hm2)
        calc
          ((min (1 / 4 : ℝ) (d0 / 65536)) / M_pe) * lamStar ^ 2 ≤ 1 * 1 :=
            mul_le_mul hdM hlams_sq_le1 (sq_nonneg _) zero_le_one
          _ = 1 := one_mul _
      exact (h1.trans hpe3_bd).trans h2
    have hpp : (∑ χ ∈ R, ∑ ψ ∈ R, aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₂ χ * aY.iw.primeError N P₂ ψ) ≤
        ((d0 / 65536) / M_pe) * lamStar ^ 2 := by
      calc
        _ ≤ ∑ χ ∈ R, ∑ ψ ∈ R, aY.iw.primeError N P₂ χ * aY.iw.primeError N P₂ ψ := by
              apply Finset.sum_le_sum; intro χ _; apply Finset.sum_le_sum; intro ψ _
              exact mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_left (aY.iw.Yk hN1 hP2_pos.le χ) (bY_le_one _ _))
                (aY.iw.Yk hN1 hP2_pos.le ψ)
        _ = (∑ χ ∈ R, aY.iw.primeError N P₂ χ) * (∑ ψ ∈ R, aY.iw.primeError N P₂ ψ) := by rw [Finset.sum_mul_sum]
        _ ≤ 1 * ((d0 / 65536) / M_pe) * lamStar ^ 2 := by
              rw [mul_assoc]
              exact mul_le_mul hpe_le1 hpe_sum (Finset.sum_nonneg fun _ _ => aY.iw.Yk hN1 hP2_pos.le _) zero_le_one
        _ = _ := by ring
    have hc6_M : 6 * aY.jR.rJ * C_Sw ^ 2 / M_pe ≤ 1 := by
      have hr1 : 0 ≤ aY.jR.rJ * C_Sw := by positivity
      have hr2 : 0 ≤ aY.jR.rJ * C_Sw ^ 2 := by positivity
      exact (div_le_one hM_pe).mpr (by dsimp [M_pe]; linarith only [hC_E1, hC_Ex, hr1, hr2])
    calc
      ‖∑ χ ∈ R, ∑ ψ ∈ R, gT_w F N P₂ m χ.character ψ.character‖
          ≤ ∑ χ ∈ R, ∑ ψ ∈ R, ‖gT_w F N P₂ m χ.character ψ.character‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ χ ∈ R, ∑ ψ ∈ R, aY.jR.rJ * (2 * kG.singular m) * aY.iw.bY χ.modulus ψ.modulus *
            ((C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ χ + aY.iw.primeError N P₂ χ)) *
              (C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ))) := by
            apply Finset.sum_le_sum; intro χ hχ
            apply Finset.sum_le_sum; intro ψ hψ
            letI : NeZero χ.modulus := ⟨χ.positive.ne'⟩
            letI : NeZero ψ.modulus := ⟨ψ.positive.ne'⟩
            have hng := norm_gT_w_le F N P₂ m (by omega) hm0 he
              χ.character ψ.character χ.primitive ψ.primitive
            have hh1 : (P₂ : ℝ) / ((Nat.lcm χ.modulus ψ.modulus : ℝ) * N) ≤ (P₂ : ℝ) / ((χ.modulus : ℝ) * N) := by
              apply div_le_div_of_nonneg_left hP2_pos.le (mul_pos (by exact_mod_cast χ.positive) hN0)
              apply mul_le_mul_of_nonneg_right _ hN0.le
              exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos χ.positive ψ.positive) (Nat.dvd_lcm_left _ _)
            have hg1 : aY.jR.g5 (S_w_char F χ.character)
                ((P₂ : ℝ) / ((Nat.lcm χ.modulus ψ.modulus : ℝ) * N)) ≤
                C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ χ + aY.iw.primeError N P₂ χ) :=
              (aY.jR.DB (continuous_S_w_char F χ.character) hh1).trans (hSwψ_g5 χ hχ)
            have hg2 : aY.jR.g5 (S_w_char F ψ.character)
                ((P₂ : ℝ) / ((Nat.lcm χ.modulus ψ.modulus : ℝ) * N)) ≤
                C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ) := by
              have hh2 : (P₂ : ℝ) / ((Nat.lcm χ.modulus ψ.modulus : ℝ) * N) ≤ (P₂ : ℝ) / ((ψ.modulus : ℝ) * N) := by
                apply div_le_div_of_nonneg_left hP2_pos.le (mul_pos (by exact_mod_cast ψ.positive) hN0)
                apply mul_le_mul_of_nonneg_right _ hN0.le
                exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos χ.positive ψ.positive) (Nat.dvd_lcm_right _ _)
              exact (aY.jR.DB (continuous_S_w_char F ψ.character) hh2).trans (hSwψ_g5 ψ hψ)
            have hbY_nn : 0 ≤ aY.iw.bY χ.modulus ψ.modulus := by unfold aY.iw.bY; positivity
            exact hng.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc8_bd hrJ.le)
              (oF_le_bY m χ.modulus ψ.modulus) (aY.iw.aOd m χ.modulus ψ.modulus)
              (mul_nonneg hrJ.le (mul_nonneg (by norm_num) hsing_pos.le)))
              (mul_le_mul hg1 hg2 (aY.jR.oX _ _)
                (mul_nonneg (mul_nonneg hC_Sw.le (Real.sqrt_nonneg _))
                  (add_nonneg (aY.iw.Nt hN0.le hP2_pos.le _) (aY.iw.Yk hN1 hP2_pos.le _))))
              (mul_nonneg (aY.jR.oX _ _) (aY.jR.oX _ _))
              (mul_nonneg (mul_nonneg hrJ.le (mul_nonneg (by norm_num) hsing_pos.le)) hbY_nn))
      _ = 2 * aY.jR.rJ * C_Sw ^ 2 * kG.singular m * (N : ℝ) *
            ((∑ χ ∈ R, ∑ ψ ∈ R, aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ * aY.iw.f7 N P₂ ψ) +
             (∑ χ ∈ R, ∑ ψ ∈ R, aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ * aY.iw.primeError N P₂ ψ) +
             (∑ χ ∈ R, ∑ ψ ∈ R, aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₂ χ * aY.iw.f7 N P₂ ψ) +
             (∑ χ ∈ R, ∑ ψ ∈ R, aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₂ χ * aY.iw.primeError N P₂ ψ)) := by
            have hterm : ∀ χ ∈ R, ∀ ψ ∈ R,
                aY.jR.rJ * (2 * kG.singular m) * aY.iw.bY χ.modulus ψ.modulus *
                  ((C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ χ + aY.iw.primeError N P₂ χ)) *
                    (C_Sw * Real.sqrt (N : ℝ) * (aY.iw.f7 N P₂ ψ + aY.iw.primeError N P₂ ψ))) =
                2 * aY.jR.rJ * C_Sw ^ 2 * kG.singular m * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                  (aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ * aY.iw.f7 N P₂ ψ +
                    aY.iw.bY χ.modulus ψ.modulus * aY.iw.f7 N P₂ χ * aY.iw.primeError N P₂ ψ +
                    aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₂ χ * aY.iw.f7 N P₂ ψ +
                    aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₂ χ * aY.iw.primeError N P₂ ψ) :=
              fun χ _ ψ _ => by ring
            rw [Finset.sum_congr rfl (fun χ hχ => Finset.sum_congr rfl (fun ψ hψ => hterm χ hχ ψ hψ))]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsqN]
      _ ≤ 2 * aY.jR.rJ * C_Sw ^ 2 * kG.singular m * (N : ℝ) *
            (δ_B * lamStar ^ 2 + 3 * (((d0 / 65536) / M_pe) * lamStar ^ 2)) := by
            have hcross2 : (∑ χ ∈ R, ∑ ψ ∈ R,
                aY.iw.bY χ.modulus ψ.modulus * aY.iw.primeError N P₂ χ * aY.iw.f7 N P₂ ψ) ≤
                ((d0 / 65536) / M_pe) * lamStar ^ 2 := by
              rw [Finset.sum_comm]
              calc
                _ = ∑ ψ ∈ R, ∑ χ ∈ R, aY.iw.bY ψ.modulus χ.modulus * aY.iw.f7 N P₂ ψ * aY.iw.primeError N P₂ χ := by
                      apply Finset.sum_congr rfl; intro ψ _
                      apply Finset.sum_congr rfl; intro χ _
                      rw [aY.iw.aoa]; ring
                _ ≤ _ := hcross
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith only [hrest_quad, hcross, hcross2, hpp]
      _ = 2 * aY.jR.rJ * C_Sw ^ 2 * δ_B * kG.singular m * (N : ℝ) * lamStar ^ 2 +
            (6 * aY.jR.rJ * C_Sw ^ 2 / M_pe) * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
      _ ≤ (2 * aY.jR.rJ * C_Sw ^ 2 * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
            have h2 : (6 * aY.jR.rJ * C_Sw ^ 2 / M_pe) * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 ≤
                1 * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by gcongr
            calc
              2 * aY.jR.rJ * C_Sw ^ 2 * δ_B * kG.singular m * (N : ℝ) * lamStar ^ 2 +
                  (6 * aY.jR.rJ * C_Sw ^ 2 / M_pe) * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2
                  ≤ 2 * aY.jR.rJ * C_Sw ^ 2 * δ_B * kG.singular m * (N : ℝ) * lamStar ^ 2 +
                      1 * (d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := add_le_add le_rfl h2
              _ = (2 * aY.jR.rJ * C_Sw ^ 2 * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
  -- Combine Steps B2 + B3 with `siegel_four_term_re_ge`
  have hdecomp := tB_w_eq_decomp F N P₂ m hPN hbudget hF_prim
  have hs_1r : (∑ ψ ∈ aY.jR.sK P₂, gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) ψ.character) =
      gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) χ₁.character +
        ∑ ψ ∈ R, gT_w F N P₂ m (1 : DirichletCharacter ℂ 1) ψ.character := by
    dsimp [R]; rw [← Finset.add_sum_erase _ _ hχ₁_P2]
  have hs_r1 : (∑ χ ∈ aY.jR.sK P₂, gT_w F N P₂ m χ.character (1 : DirichletCharacter ℂ 1)) =
      gT_w F N P₂ m χ₁.character (1 : DirichletCharacter ℂ 1) +
        ∑ χ ∈ R, gT_w F N P₂ m χ.character (1 : DirichletCharacter ℂ 1) := by
    dsimp [R]; rw [← Finset.add_sum_erase _ _ hχ₁_P2]
  have hs_rr : (∑ χ ∈ aY.jR.sK P₂, ∑ ψ ∈ aY.jR.sK P₂, gT_w F N P₂ m χ.character ψ.character) =
      gT_w F N P₂ m χ₁.character χ₁.character +
        (∑ ψ ∈ R, gT_w F N P₂ m χ₁.character ψ.character) +
        (∑ χ ∈ R, gT_w F N P₂ m χ.character χ₁.character) +
        (∑ χ ∈ R, ∑ ψ ∈ R, gT_w F N P₂ m χ.character ψ.character) := by
    dsimp [R]
    rw [← Finset.add_sum_erase _ _ hχ₁_P2, ← Finset.add_sum_erase _ _ hχ₁_P2]
    have hsplit_col : (∑ χ ∈ (aY.jR.sK P₂).erase χ₁, ∑ ψ ∈ aY.jR.sK P₂, gT_w F N P₂ m χ.character ψ.character) =
        (∑ χ ∈ (aY.jR.sK P₂).erase χ₁, gT_w F N P₂ m χ.character χ₁.character) +
          ∑ χ ∈ (aY.jR.sK P₂).erase χ₁, ∑ ψ ∈ (aY.jR.sK P₂).erase χ₁, gT_w F N P₂ m χ.character ψ.character := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro χ _
      rw [← Finset.add_sum_erase _ _ hχ₁_P2]
    rw [hsplit_col]
    ring
  let S4 : ℂ :=
    aY.qL.series (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m * (CX.l6 N Y m : ℂ) -
      aY.qL.series (1 : DirichletCharacter ℂ 1) χ₁.character m * I_1_beta N Y β₁ m -
      aY.qL.series χ₁.character (1 : DirichletCharacter ℂ 1) m * I_1_beta N Y β₁ m +
      aY.qL.series χ₁.character χ₁.character m * I_beta_beta N Y β₁ m
  have hdiff_norm : ‖tB_w F N P₂ m - S4‖ ≤ (d0 / 64) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    let c1 : DirichletCharacter ℂ 1 := 1
    have heq_sum : tB_w F N P₂ m - S4 =
        (gT_w F N P₂ m c1 c1 - aY.qL.series c1 c1 m * (CX.l6 N Y m : ℂ)) +
        (gT_w F N P₂ m c1 χ₁.character - (-(aY.qL.series c1 χ₁.character m * I_1_beta N Y β₁ m))) +
        (gT_w F N P₂ m χ₁.character c1 - (-(aY.qL.series χ₁.character c1 m * I_1_beta N Y β₁ m))) +
        (gT_w F N P₂ m χ₁.character χ₁.character - aY.qL.series χ₁.character χ₁.character m * I_beta_beta N Y β₁ m) +
        (∑ ψ ∈ R, gT_w F N P₂ m c1 ψ.character) +
        (∑ χ ∈ R, gT_w F N P₂ m χ.character c1) +
        (∑ ψ ∈ R, gT_w F N P₂ m χ₁.character ψ.character) +
        (∑ χ ∈ R, gT_w F N P₂ m χ.character χ₁.character) +
        (∑ χ ∈ R, ∑ ψ ∈ R, gT_w F N P₂ m χ.character ψ.character) := by
      dsimp [S4, c1]
      rw [hdecomp, hs_1r, hs_r1, hs_rr]
      ring
    have htri : ‖tB_w F N P₂ m - S4‖ ≤
        ‖gT_w F N P₂ m c1 c1 - aY.qL.series c1 c1 m * (CX.l6 N Y m : ℂ)‖ +
        ‖gT_w F N P₂ m c1 χ₁.character - (-(aY.qL.series c1 χ₁.character m * I_1_beta N Y β₁ m))‖ +
        ‖gT_w F N P₂ m χ₁.character c1 - (-(aY.qL.series χ₁.character c1 m * I_1_beta N Y β₁ m))‖ +
        ‖gT_w F N P₂ m χ₁.character χ₁.character - aY.qL.series χ₁.character χ₁.character m * I_beta_beta N Y β₁ m‖ +
        ‖∑ ψ ∈ R, gT_w F N P₂ m c1 ψ.character‖ +
        ‖∑ χ ∈ R, gT_w F N P₂ m χ.character c1‖ +
        ‖∑ ψ ∈ R, gT_w F N P₂ m χ₁.character ψ.character‖ +
        ‖∑ χ ∈ R, gT_w F N P₂ m χ.character χ₁.character‖ +
        ‖∑ χ ∈ R, ∑ ψ ∈ R, gT_w F N P₂ m χ.character ψ.character‖ := by
      rw [heq_sum]
      have htri1 : ∀ (a b : ℂ) (c : ℝ), ‖a + b‖ ≤ c → ∀ d : ℂ, ‖a + b + d‖ ≤ c + ‖d‖ :=
        fun a b c hc d => (norm_add_le _ _).trans (add_le_add hc le_rfl)
      have t1 : ‖(gT_w F N P₂ m c1 c1 - aY.qL.series c1 c1 m * (CX.l6 N Y m : ℂ)) +
          (gT_w F N P₂ m c1 χ₁.character - (-(aY.qL.series c1 χ₁.character m * I_1_beta N Y β₁ m)))‖ ≤
          ‖gT_w F N P₂ m c1 c1 - aY.qL.series c1 c1 m * (CX.l6 N Y m : ℂ)‖ +
          ‖gT_w F N P₂ m c1 χ₁.character - (-(aY.qL.series c1 χ₁.character m * I_1_beta N Y β₁ m))‖ := norm_add_le _ _
      exact htri1 _ _ _ (htri1 _ _ _ (htri1 _ _ _ (htri1 _ _ _ (htri1 _ _ _ (htri1 _ _ _ (htri1 _ _ _ t1 _) _) _) _) _) _) _
    have hsum_bd : ‖tB_w F N P₂ m - S4‖ ≤ (d0 / 64) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
      have hcomb :
          (d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (8 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (16 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (24 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (2 * aY.jR.rJ * C_Sw ^ 2 * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2
            ≤ (d0 / 64) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
        have htot : ((48 * C_Ex + 16 * aY.jR.rJ * C_Sw + 2 * aY.jR.rJ * C_Sw ^ 2) * δ_B +
            (4 * d0 / 512 + 5 * d0 / 65536)) ≤ d0 / 64 := by
          have hd : (48 * C_Ex + 16 * aY.jR.rJ * C_Sw + 2 * aY.jR.rJ * C_Sw ^ 2) * δ_B ≤ d0 / 256 := hδ_tot
          linarith only [hd, hd0]
        calc
          _ = ((48 * C_Ex + 16 * aY.jR.rJ * C_Sw + 2 * aY.jR.rJ * C_Sw ^ 2) * δ_B +
                (4 * d0 / 512 + 5 * d0 / 65536)) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by ring
          _ ≤ (d0 / 64) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by gcongr
      have hsums :
          ‖gT_w F N P₂ m c1 c1 - aY.qL.series c1 c1 m * (CX.l6 N Y m : ℂ)‖ +
          ‖gT_w F N P₂ m c1 χ₁.character - (-(aY.qL.series c1 χ₁.character m * I_1_beta N Y β₁ m))‖ +
          ‖gT_w F N P₂ m χ₁.character c1 - (-(aY.qL.series χ₁.character c1 m * I_1_beta N Y β₁ m))‖ +
          ‖gT_w F N P₂ m χ₁.character χ₁.character - aY.qL.series χ₁.character χ₁.character m * I_beta_beta N Y β₁ m‖ +
          ‖∑ ψ ∈ R, gT_w F N P₂ m c1 ψ.character‖ +
          ‖∑ χ ∈ R, gT_w F N P₂ m χ.character c1‖ +
          ‖∑ ψ ∈ R, gT_w F N P₂ m χ₁.character ψ.character‖ +
          ‖∑ χ ∈ R, gT_w F N P₂ m χ.character χ₁.character‖ +
          ‖∑ χ ∈ R, ∑ ψ ∈ R, gT_w F N P₂ m χ.character ψ.character‖ ≤
          (d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (8 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (16 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (24 * C_Ex * δ_B + d0 / 512) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (4 * aY.jR.rJ * C_Sw * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 +
          (2 * aY.jR.rJ * C_Sw ^ 2 * δ_B + d0 / 65536) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
        exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          h11_err h1c_err) hc1_err) hcc_err) hrem_1_rest) hrem_rest_1) hrem_χ₁_rest) hrem_rest_χ₁) hrem_rest_rest
      exact (htri.trans hsums).trans hcomb
    exact hsum_bd
  have hS4_re' : (d0 / 32) * kG.singular m * (N : ℝ) * lamStar ^ 2 ≤ S4.re :=
    siegel_four_term_re_ge χ₁ hsq₁ hβ_pos hβ_hi hN1000 hm_lo hm_hi he
  have hre_diff : (S4 - tB_w F N P₂ m).re ≤ (d0 / 64) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
    calc
      (S4 - tB_w F N P₂ m).re ≤ ‖S4 - tB_w F N P₂ m‖ := Complex.re_le_norm _
      _ = ‖tB_w F N P₂ m - S4‖ := norm_sub_rev _ _
      _ ≤ (d0 / 64) * kG.singular m * (N : ℝ) * lamStar ^ 2 := hdiff_norm
  have heq_re : (tB_w F N P₂ m).re = S4.re - (S4 - tB_w F N P₂ m).re := by
    rw [Complex.sub_re]; ring
  have hfin : (d0 / 64) * kG.singular m * (N : ℝ) * lamStar ^ 2 ≤ (tB_w F N P₂ m).re := by
    linarith only [hS4_re', hre_diff, heq_re]
  exact hfin

set_option maxHeartbeats 4000000 in
lemma major_arcs_dichotomy :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ 16 * θ₁ ≤ 1 / 1000 ∧
    ∀ ε_maj : ℝ, 0 < ε_maj →
      ∃ N₀ : ℕ, 1000 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        ∃ P : ℕ, 1 ≤ P ∧ (P : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) ∧ (N : ℝ) ^ θ₁ / 2 ≤ (P : ℝ) ∧
          ∃ c_maj : ℝ, (N : ℝ) ^ (-ε_maj) ≤ c_maj ∧
            ∀ m : ℕ, N / 2 < m → m ≤ N → Even m →
              c_maj * (N : ℝ) ≤
                (tB_w ((Finset.Ioc (N / 10) N).filter Nat.Prime) N P m).re := by
  let d0 : ℝ := Binary13.Products.dO
  have hd0 : 0 < d0 := Binary13.Products.qQ
  have hrJ : 0 < aY.jR.rJ := aY.jR.Wl
  obtain ⟨c_P, hcP, _, hP_nr, hP_ord, _, _⟩ := ZeroRepulsion.page_zero_free_all
  obtain ⟨c_DH, c'_DH, hcDH, hcDH', hDH_prim, hDH_gen⟩ := ZeroRepulsion.deuring_heilbronn_primitive
  obtain ⟨C_Sw, hC_Sw, hSw⟩ := g5_S_w_char_le
  obtain ⟨C_Ex, hC_Ex, hEx⟩ := g5_E_ex_le
  obtain ⟨C_aHv, hC_aHv, haHv⟩ := aY.iw.aHv
  obtain ⟨C_aAW, hC_aAW, haAW⟩ := aY.iw.aAW
  let K_η : ℝ := 16 * aY.jR.rJ * C_Sw * C_aAW + 2 * aY.jR.rJ * C_Sw ^ 2 * C_aHv + 1
  have hK_η : 0 < K_η := by positivity
  let η₀ : ℝ := max 1 (1000 * Real.log (16 * K_η / d0))
  have hη0 : 1 ≤ η₀ := le_max_left _ _
  have hexp_η : Real.exp (-η₀ / 1000) ≤ d0 / (16 * K_η) := by
    have hlog_le : Real.log (16 * K_η / d0) ≤ η₀ / 1000 := by
      have := le_max_right (1 : ℝ) (1000 * Real.log (16 * K_η / d0))
      linarith
    calc
      Real.exp (-η₀ / 1000) ≤ Real.exp (-Real.log (16 * K_η / d0)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (16 * K_η / d0)))⁻¹ := Real.exp_neg _
      _ = (16 * K_η / d0)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = d0 / (16 * K_η) := by field_simp
  have hη_mix : 16 * aY.jR.rJ * C_Sw * C_aAW * Real.exp (-η₀ / 1000) ≤ d0 / 16 := by
    have hk_ge : 16 * aY.jR.rJ * C_Sw * C_aAW ≤ K_η := by
      dsimp [K_η]
      have h2 : 0 ≤ 2 * aY.jR.rJ * C_Sw ^ 2 * C_aHv := by positivity
      linarith only [h2]
    calc
      16 * aY.jR.rJ * C_Sw * C_aAW * Real.exp (-η₀ / 1000)
          ≤ K_η * (d0 / (16 * K_η)) := mul_le_mul hk_ge hexp_η (by positivity) hK_η.le
      _ = d0 / 16 := by field_simp [hK_η.ne']
  have hη_quad : 2 * aY.jR.rJ * C_Sw ^ 2 * C_aHv * Real.exp (-η₀ / 1000) ≤ d0 / 16 := by
    have hk_ge : 2 * aY.jR.rJ * C_Sw ^ 2 * C_aHv ≤ K_η := by
      dsimp [K_η]
      have h1 : 0 ≤ 16 * aY.jR.rJ * C_Sw * C_aAW := by positivity
      linarith only [h1]
    calc
      2 * aY.jR.rJ * C_Sw ^ 2 * C_aHv * Real.exp (-η₀ / 1000)
          ≤ K_η * (d0 / (16 * K_η)) := mul_le_mul hk_ge hexp_η (by positivity) hK_η.le
      _ = d0 / 16 := by field_simp [hK_η.ne']
  let B_coef : ℝ := max (4 * C_Ex) (256 * (48 * C_Ex + 16 * aY.jR.rJ * C_Sw + 2 * aY.jR.rJ * C_Sw ^ 2 + 1) / d0)
  have hB_coef : 0 < B_coef := lt_max_of_lt_left (by positivity)
  let δ_B : ℝ := min 1 (1 / B_coef)
  have hδB : 0 < δ_B := lt_min zero_lt_one (by positivity)
  have hδ_1 : δ_B ≤ 1 := min_le_left _ _
  have hδ_Ex1 : C_Ex * δ_B ≤ 1 / 4 := by
    have h1 : δ_B ≤ 1 / (4 * C_Ex) := (min_le_right _ _).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (le_max_left _ _))
    calc
      C_Ex * δ_B ≤ C_Ex * (1 / (4 * C_Ex)) := mul_le_mul_of_nonneg_left h1 hC_Ex.le
      _ = 1 / 4 := by field_simp [hC_Ex.ne']
  have hδ_tot : (48 * C_Ex + 16 * aY.jR.rJ * C_Sw + 2 * aY.jR.rJ * C_Sw ^ 2) * δ_B ≤ d0 / 256 := by
    let S_c := 48 * C_Ex + 16 * aY.jR.rJ * C_Sw + 2 * aY.jR.rJ * C_Sw ^ 2 + 1
    have hSc : 0 < S_c := by positivity
    have h1 : δ_B ≤ d0 / (256 * S_c) := (min_le_right _ _).trans (by
      rw [div_le_div_iff₀ hB_coef (by positivity), one_mul]
      calc
        256 * S_c = (256 * S_c / d0) * d0 := by field_simp [hd0.ne']
        _ ≤ B_coef * d0 := mul_le_mul_of_nonneg_right (le_max_right _ _) hd0.le
        _ = d0 * B_coef := mul_comm _ _)
    calc
      (48 * C_Ex + 16 * aY.jR.rJ * C_Sw + 2 * aY.jR.rJ * C_Sw ^ 2) * δ_B
          ≤ S_c * (d0 / (256 * S_c)) := mul_le_mul (by dsimp [S_c]; linarith) h1 hδB.le hSc.le
      _ = d0 / 256 := by field_simp [hSc.ne']
  let L₁ : ℝ := 4800 * max 1 (Real.log (4 * (Real.sqrt C_aHv + 1) / δ_B))
  let L₂ : ℝ := 2400 * max 1 (Real.log (4 * (C_aAW + C_aHv + 1) * Real.exp η₀ / δ_B))
  have hL₁ : 0 < L₁ := by positivity
  have hL₂ : 0 < L₂ := by positivity
  let M_θ : ℝ := max (max 16000 (24 * η₀ / c_P))
    (max (max (24 * η₀ / (c'_DH * Real.exp (-10))) (24 / c'_DH))
      (max (960000 / c_DH) (max (L₁ / c_DH) (L₂ / c_DH))))
  have hM_θ : 16000 ≤ M_θ := (le_max_left _ _).trans (le_max_left _ _)
  have hM_θ_pos : 0 < M_θ := by linarith
  let θ₁ : ℝ := 1 / M_θ
  have hθ0 : 0 < θ₁ := by positivity
  have hθ16 : 16 * θ₁ ≤ 1 / 1000 := by
    rw [show (16 * θ₁ = 16 / M_θ) from by dsimp [θ₁]; ring, div_le_div_iff₀ hM_θ_pos (by norm_num)]
    linarith
  have hθP : 24 * θ₁ * η₀ ≤ c_P := by
    have hm : 24 * η₀ / c_P ≤ M_θ := (le_max_right _ _).trans (le_max_left _ _)
    rw [div_le_iff₀ hcP] at hm
    dsimp [θ₁]
    rw [show 24 * (1 / M_θ) * η₀ = (24 * η₀) / M_θ from by ring, div_le_iff₀ hM_θ_pos]
    linarith
  have hθ_exp : 24 * θ₁ * η₀ ≤ c'_DH * Real.exp (-10) := by
    have hm : 24 * η₀ / (c'_DH * Real.exp (-10)) ≤ M_θ :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ (mul_pos hcDH' (Real.exp_pos _))] at hm
    dsimp [θ₁]
    rw [show 24 * (1 / M_θ) * η₀ = (24 * η₀) / M_θ from by ring, div_le_iff₀ hM_θ_pos]
    linarith
  have hθ24 : 24 * θ₁ ≤ c'_DH := by
    have hm : 24 / c'_DH ≤ M_θ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ hcDH'] at hm
    dsimp [θ₁]
    rw [show 24 * (1 / M_θ) = 24 / M_θ from by ring, div_le_iff₀ hM_θ_pos]
    linarith
  have hθE48 : 20 ≤ c_DH / (48000 * θ₁) := by
    have hm : 960000 / c_DH ≤ M_θ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ hcDH] at hm
    dsimp [θ₁]
    rw [show c_DH / (48000 * (1 / M_θ)) = c_DH * M_θ / 48000 from by field_simp, le_div_iff₀ (by norm_num)]
    linarith
  have hθE168 : 20 ≤ c_DH / (168 * θ₁) := hθE48.trans
    (div_le_div_of_nonneg_left hcDH.le (by positivity) (by linarith))
  have hδ_hi : (Real.sqrt C_aHv + 1) * Real.exp (-10 * (c_DH / (48000 * θ₁))) ≤ δ_B / 4 := by
    have hm : L₁ / c_DH ≤ M_θ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [div_le_iff₀ hcDH] at hm
    have hL₁_le : L₁ ≤ c_DH / θ₁ := by
      dsimp [θ₁]; rw [one_div, div_inv_eq_mul]; linarith
    have hexp_le : Real.log (4 * (Real.sqrt C_aHv + 1) / δ_B) ≤ 10 * (c_DH / (48000 * θ₁)) := by
      have h1 : 4800 * Real.log (4 * (Real.sqrt C_aHv + 1) / δ_B) ≤ L₁ := by
        dsimp [L₁]; gcongr; exact le_max_right _ _
      have h2 : 10 * (c_DH / (48000 * θ₁)) = (c_DH / θ₁) / 4800 := by ring
      linarith
    have hexp : Real.exp (-10 * (c_DH / (48000 * θ₁))) ≤ δ_B / (4 * (Real.sqrt C_aHv + 1)) := by
      calc
        Real.exp (-10 * (c_DH / (48000 * θ₁)))
            ≤ Real.exp (-Real.log (4 * (Real.sqrt C_aHv + 1) / δ_B)) := Real.exp_le_exp.mpr (by linarith)
        _ = (4 * (Real.sqrt C_aHv + 1) / δ_B)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ_B / (4 * (Real.sqrt C_aHv + 1)) := by field_simp
    calc
      (Real.sqrt C_aHv + 1) * Real.exp (-10 * (c_DH / (48000 * θ₁)))
          ≤ (Real.sqrt C_aHv + 1) * (δ_B / (4 * (Real.sqrt C_aHv + 1))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = δ_B / 4 := by field_simp [(by positivity : Real.sqrt C_aHv + 1 ≠ 0)]
  have hδ_lo : (C_aAW + C_aHv + 1) * Real.exp η₀ * Real.exp (-10 * (c_DH / (24000 * θ₁))) ≤ δ_B / 4 := by
    have hm : L₂ / c_DH ≤ M_θ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [div_le_iff₀ hcDH] at hm
    have hL₂_le : L₂ ≤ c_DH / θ₁ := by
      dsimp [θ₁]; rw [one_div, div_inv_eq_mul]; linarith
    have hexp_le : Real.log (4 * (C_aAW + C_aHv + 1) * Real.exp η₀ / δ_B) ≤ 10 * (c_DH / (24000 * θ₁)) := by
      have h1 : 2400 * Real.log (4 * (C_aAW + C_aHv + 1) * Real.exp η₀ / δ_B) ≤ L₂ := by
        dsimp [L₂]; gcongr; exact le_max_right _ _
      have h2 : 10 * (c_DH / (24000 * θ₁)) = (c_DH / θ₁) / 2400 := by ring
      linarith
    have hexp : Real.exp (-10 * (c_DH / (24000 * θ₁))) ≤ δ_B / (4 * (C_aAW + C_aHv + 1) * Real.exp η₀) := by
      calc
        Real.exp (-10 * (c_DH / (24000 * θ₁)))
            ≤ Real.exp (-Real.log (4 * (C_aAW + C_aHv + 1) * Real.exp η₀ / δ_B)) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = (4 * (C_aAW + C_aHv + 1) * Real.exp η₀ / δ_B)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ_B / (4 * (C_aAW + C_aHv + 1) * Real.exp η₀) := by field_simp
    calc
      (C_aAW + C_aHv + 1) * Real.exp η₀ * Real.exp (-10 * (c_DH / (24000 * θ₁)))
          ≤ (C_aAW + C_aHv + 1) * Real.exp η₀ * (δ_B / (4 * (C_aAW + C_aHv + 1) * Real.exp η₀)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = δ_B / 4 := by
            have hne : (C_aAW + C_aHv + 1) * Real.exp η₀ ≠ 0 := by positivity
            field_simp [hne]
  obtain ⟨N_A, hN_A, hA⟩ := major_arcs_branch_A η₀ θ₁ c_P C_Sw C_aHv C_aAW
    hη0 hθ0 hθ16 hcP hθP hP_nr hC_Sw hSw hC_aHv haHv hC_aAW haAW hη_mix hη_quad
  obtain ⟨N_B0, hN_B0, hB0⟩ := major_arcs_branch_B_zeros η₀ θ₁ c_DH c'_DH C_aHv C_aAW δ_B
    hη0 hθ0 hθ16 hcDH hcDH' hDH_gen hθ_exp hθE48 hC_aHv haHv hC_aAW haAW hδB hδ_hi hδ_lo
  obtain ⟨N_B, hN_B, hB⟩ := major_arcs_branch_B η₀ θ₁ c_DH c'_DH C_Sw C_Ex δ_B
    hη0 hθ0 hθ16 hcDH hcDH' hDH_prim hθ24 hθE168 hC_Sw hSw hC_Ex hEx hδB hδ_1 hδ_Ex1 hδ_tot N_B0 hN_B0 hB0
  refine ⟨θ₁, hθ0, hθ16, ?_⟩
  intro ε_maj hε_maj
  let ε_sig : ℝ := min (1 / 2 : ℝ) (ε_maj / (4 * θ₁))
  have hε_sig0 : 0 < ε_sig := lt_min (by norm_num) (by positivity)
  have hε_sig1 : ε_sig ≤ 1 / 2 := min_le_left _ _
  obtain ⟨c_S, hcS, hsiegel⟩ := siegel_beta_lower_eps ε_sig hε_sig0 hε_sig1
  let c_Smin : ℝ := min 1 (c_S ^ 2)
  have hc_Smin : 0 < c_Smin := lt_min zero_lt_one (sq_pos_of_pos hcS)
  have h_log_atTop : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N_log, hN_log⟩ := Filter.eventually_atTop.1 (h_log_atTop.eventually_ge_atTop 1)
  obtain ⟨N_P, hN_P⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop hθ0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2)
  obtain ⟨N_23, hN_23⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop (by positivity : 0 < 23 * θ₁)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4)
  have h_epsA : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-ε_maj)) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε_maj).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N_epsA, hN_epsA⟩ := Filter.eventually_atTop.1 (h_epsA.eventually_le_const (by positivity : 0 < d0 / 8))
  have h_epsB : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(ε_maj / 2))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < ε_maj / 2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N_epsB, hN_epsB⟩ := Filter.eventually_atTop.1
    (h_epsB.eventually_le_const (by positivity : 0 < (d0 / 64) * c_Smin))
  let N₀ : ℕ := max (max N_A N_B) (max (max N_log N_P) (max N_23 (max N_epsA N_epsB)))
  refine ⟨N₀, le_trans hN_A (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N hN
  have hN0 : (0 : ℝ) < N := by
    have : 1000 ≤ N := le_trans hN_A (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hN
    positivity
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1000 ≤ N := le_trans hN_A (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hN
    exact_mod_cast (by omega : 1 ≤ N)
  have hlog1 : 1 ≤ Real.log (N : ℝ) := hN_log N (by omega)
  by_cases hex : ∃ χ₁ ∈ aY.jR.sK ⌊(N : ℝ) ^ θ₁⌋₊, ∃ β₁ : ℝ,
      1 - η₀ / Real.log (N : ℝ) < β₁ ∧ β₁ < 1 ∧ χ₁.L (β₁ : ℂ) = 0
  · obtain ⟨χ₁, hχ₁_P1, β₁, hβ_lo, hβ_hi, hzβ⟩ := hex
    let P₂ := ⌊(N : ℝ) ^ (4 * θ₁)⌋₊
    let lamStar := min 1 ((1 - β₁) * Real.log (N : ℝ))
    have hq₁ : χ₁.modulus ≤ ⌊(N : ℝ) ^ θ₁⌋₊ := aY.jR.awb hχ₁_P1
    have hq₁_N : (χ₁.modulus : ℝ) ≤ (N : ℝ) ^ θ₁ :=
      (by exact_mod_cast hq₁ : (χ₁.modulus : ℝ) ≤ ⌊(N : ℝ) ^ θ₁⌋₊).trans (Nat.floor_le (by positivity))
    have h4N24 : 4 * (χ₁.modulus : ℝ) ≤ (N : ℝ) ^ (24 * θ₁) := by
      have h23 : (4 : ℝ) ≤ (N : ℝ) ^ (23 * θ₁) := hN_23 N (by omega)
      calc
        4 * (χ₁.modulus : ℝ) ≤ (N : ℝ) ^ (23 * θ₁) * (N : ℝ) ^ θ₁ := by gcongr
        _ = (N : ℝ) ^ (24 * θ₁) := by rw [← Real.rpow_add hN0]; congr 1; ring
    letI : NeZero χ₁.modulus := ⟨χ₁.positive.ne'⟩
    have hlogH_bd : Goldbach.logHeight χ₁.modulus 0 ≤ 24 * θ₁ * Real.log (N : ℝ) := by
      have harg : 2 * (χ₁.modulus : ℝ) * (2 + |(0 : ℝ)|) = 4 * (χ₁.modulus : ℝ) := by simp [abs_zero]; ring
      unfold Goldbach.logHeight
      rw [harg]
      calc
        Real.log (4 * (χ₁.modulus : ℝ)) ≤ Real.log ((N : ℝ) ^ (24 * θ₁)) :=
          Real.log_le_log (mul_pos (by norm_num) (Nat.cast_pos.mpr χ₁.positive)) h4N24
        _ = 24 * θ₁ * Real.log (N : ℝ) := Real.log_rpow hN0 _
    have hlogH_pos : 0 < Goldbach.logHeight χ₁.modulus 0 :=
      zero_lt_one.trans_le (Goldbach.logHeight_ge_one _ _)
    have hc_le : 1 - β₁ < c_P / Goldbach.logHeight χ₁.modulus 0 := by
      have h1 : 1 - β₁ < η₀ / Real.log (N : ℝ) := by linarith
      have h2 : η₀ / Real.log (N : ℝ) ≤ c_P / Goldbach.logHeight χ₁.modulus 0 := by
        rw [div_le_div_iff₀ (by linarith) hlogH_pos]
        calc
          η₀ * Goldbach.logHeight χ₁.modulus 0 ≤ η₀ * (24 * θ₁ * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogH_bd (by linarith)
          _ = (24 * θ₁ * η₀) * Real.log (N : ℝ) := by ring
          _ ≤ c_P * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hθP (by linarith)
      exact lt_of_lt_of_le h1 h2
    have hz_reg : Goldbach.regularizedL χ₁.character (β₁ : ℂ) = 0 := by
      simpa [Goldbach.regularizedL, χ₁.nontrivial, OAI.Ostmann.PrimitiveComplexCharacter.L] using hzβ
    have hsq₁ : χ₁.character ^ 2 = 1 := by
      by_contra hnsq
      have hbd := hP_nr χ₁.modulus χ₁.character (β₁ : ℂ) hz_reg (Or.inl hnsq)
      simp only [Complex.ofReal_re, Complex.ofReal_im] at hbd
      linarith
    have hordβ : analyticOrderNatAt χ₁.L (β₁ : ℂ) = 1 := by
      have ho := hP_ord χ₁.modulus χ₁.character β₁ χ₁.nontrivial hsq₁ hz_reg hc_le.le
      simpa [Goldbach.regularizedL, χ₁.nontrivial, OAI.Ostmann.PrimitiveComplexCharacter.L] using ho
    have hP2_rpow : (2 : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) := by
      have h1 : (2 : ℝ) ≤ (N : ℝ) ^ θ₁ := hN_P N (by omega)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hP2_lt : (N : ℝ) ^ (4 * θ₁) < (P₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hP2_ge1 : 1 ≤ P₂ := by
      by_contra! h0
      have hz : P₂ = 0 := Nat.lt_one_iff.mp h0
      rw [hz, Nat.cast_zero, zero_add] at hP2_lt
      linarith
    have hP2_le : (P₂ : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) := Nat.floor_le (by positivity)
    have hP2_lo : (N : ℝ) ^ θ₁ / 2 ≤ (P₂ : ℝ) := by
      have : (N : ℝ) ^ θ₁ ≤ (N : ℝ) ^ (4 * θ₁) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      linarith
    let c_maj : ℝ := (d0 / 64) * lamStar ^ 2
    have hlams_bd : c_Smin * (N : ℝ) ^ (-(ε_maj / 2)) ≤ lamStar ^ 2 := by
      by_cases hl1 : 1 ≤ (1 - β₁) * Real.log (N : ℝ)
      · rw [show lamStar = 1 from min_eq_left hl1, one_pow]
        have h1 : (N : ℝ) ^ (-(ε_maj / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr (by positivity))
        have h2 : c_Smin ≤ 1 := min_le_left _ _
        nlinarith [Real.rpow_nonneg hN0.le (-(ε_maj / 2))]
      · push Not at hl1
        rw [show lamStar = (1 - β₁) * Real.log (N : ℝ) from min_eq_right hl1.le]
        have hs := hsiegel χ₁.modulus χ₁.character χ₁.primitive χ₁.nontrivial hsq₁ β₁ hβ_hi hzβ
        have h1β : c_S * (N : ℝ) ^ (-(ε_maj / 4)) ≤ 1 - β₁ := by
          have hexp : -(ε_maj / 4) ≤ -(θ₁ * ε_sig) := by
            have : θ₁ * ε_sig ≤ ε_maj / 4 := by
              have h1 : ε_sig ≤ ε_maj / (4 * θ₁) := min_le_right _ _
              calc θ₁ * ε_sig ≤ θ₁ * (ε_maj / (4 * θ₁)) := mul_le_mul_of_nonneg_left h1 hθ0.le
                _ = ε_maj / 4 := by field_simp [hθ0.ne']
            linarith
          calc
            c_S * (N : ℝ) ^ (-(ε_maj / 4)) ≤ c_S * (N : ℝ) ^ (-(θ₁ * ε_sig)) := by gcongr
            _ = c_S * ((N : ℝ) ^ θ₁) ^ (-ε_sig) := by rw [← Real.rpow_mul hN0.le]; congr 1; ring
            _ ≤ c_S * (χ₁.modulus : ℝ) ^ (-ε_sig) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast χ₁.positive) hq₁_N
                (by linarith)) hcS.le
            _ ≤ 1 - β₁ := hs
        have hlam_lo : c_S * (N : ℝ) ^ (-(ε_maj / 4)) ≤ (1 - β₁) * Real.log (N : ℝ) := by
          calc
            c_S * (N : ℝ) ^ (-(ε_maj / 4)) ≤ (1 - β₁) * 1 := (mul_one (1 - β₁)).symm ▸ h1β
            _ ≤ (1 - β₁) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left hlog1 (by linarith)
        have hsq' := pow_le_pow_left₀ (by positivity) hlam_lo 2
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(ε_maj / 4))), ← Real.rpow_mul hN0.le] at hsq'
        have hpow_eq : (-(ε_maj / 4)) * ((2 : ℕ) : ℝ) = -(ε_maj / 2) := by push_cast; ring
        rw [hpow_eq] at hsq'
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hN0.le _)).trans hsq'
    have hcmaj_ge : (N : ℝ) ^ (-ε_maj) ≤ c_maj := by
      have hsp : (N : ℝ) ^ (-ε_maj) = (N : ℝ) ^ (-(ε_maj / 2)) * (N : ℝ) ^ (-(ε_maj / 2)) := by
        rw [← Real.rpow_add hN0]; congr 1; ring
      have hhalf : (N : ℝ) ^ (-(ε_maj / 2)) ≤ (d0 / 64) * c_Smin := hN_epsB N (by omega)
      calc
        (N : ℝ) ^ (-ε_maj) = (N : ℝ) ^ (-(ε_maj / 2)) * (N : ℝ) ^ (-(ε_maj / 2)) := hsp
        _ ≤ ((d0 / 64) * c_Smin) * (N : ℝ) ^ (-(ε_maj / 2)) :=
          mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hN0.le _)
        _ = (d0 / 64) * (c_Smin * (N : ℝ) ^ (-(ε_maj / 2))) := by ring
        _ ≤ c_maj := mul_le_mul_of_nonneg_left hlams_bd (by positivity)
    refine ⟨P₂, hP2_ge1, hP2_le, hP2_lo, c_maj, hcmaj_ge, ?_⟩
    intro m hm_lo hm_hi he
    have hbm := hB N (by omega) χ₁ β₁ hχ₁_P1 hsq₁ hβ_lo hβ_hi hzβ hordβ m hm_lo hm_hi he
    have h1m : (1 : ℝ) ≤ kG.singular m := kG.P7 m
    have h1 : c_maj * (N : ℝ) ≤ (d0 / 64) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by
      dsimp [c_maj]
      calc
        (d0 / 64) * lamStar ^ 2 * (N : ℝ)
            = (d0 / 64) * 1 * (N : ℝ) * lamStar ^ 2 := by ring
        _ ≤ (d0 / 64) * kG.singular m * (N : ℝ) * lamStar ^ 2 := by gcongr
    exact h1.trans hbm
  · let P₁ := ⌊(N : ℝ) ^ θ₁⌋₊
    have hP1_rpow : (2 : ℝ) ≤ (N : ℝ) ^ θ₁ := hN_P N (by omega)
    have hP1_lt : (N : ℝ) ^ θ₁ < (P₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hP1_ge1 : 1 ≤ P₁ := by
      by_contra! h0
      have hz : P₁ = 0 := Nat.lt_one_iff.mp h0
      rw [hz, Nat.cast_zero, zero_add] at hP1_lt
      linarith
    have hP1_le : (P₁ : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hP1_lo : (N : ℝ) ^ θ₁ / 2 ≤ (P₁ : ℝ) := by linarith
    refine ⟨P₁, hP1_ge1, hP1_le, hP1_lo, d0 / 8, hN_epsA N (by omega), ?_⟩
    intro m hm_lo hm_hi he
    have ham := hA N (by omega) hex m hm_lo hm_hi he
    have h1m : (1 : ℝ) ≤ kG.singular m := kG.P7 m
    have h1 : (d0 / 8) * (N : ℝ) ≤ (d0 / 8) * kG.singular m * (N : ℝ) := by
      calc
        (d0 / 8) * (N : ℝ) = (d0 / 8) * 1 * (N : ℝ) := by ring
        _ ≤ (d0 / 8) * kG.singular m * (N : ℝ) := by gcongr
    exact h1.trans ham

end MajorArcs

/-!
## Section 4: Minor Arcs, Hölder Combination, and Main Theorem
-/
section MinorArcs

open Finset Real Complex MeasureTheory Set Filter Topology u9.BombieriVinogradov.qA
open scoped BigOperators Classical Interval

lemma dS_eq_ePhase (x : ℝ) : dS x = ePhase x := by
  unfold dS ePhase circleMap
  simp

lemma dS_eq_wave (x : ℝ) : dS x = Binary13.q5.wave x := by
  unfold dS Binary13.q5.wave circleMap
  simp

lemma S_w_eq_sub_series {Y N : ℕ} (hYN : Y ≤ N) (t : ℝ) :
    S_w ((Finset.Ioc Y N).filter Nat.Prime) t =
      Binary13.q5.series N Binary13.q5.primeLog t -
        Binary13.q5.series Y Binary13.q5.primeLog t := by
  let g : ℕ → ℂ := fun k =>
    if k.Prime then ((Real.log (k : ℝ) : ℝ) : ℂ) * Binary13.q5.wave ((k : ℝ) * t) else 0
  have hS : S_w ((Finset.Ioc Y N).filter Nat.Prime) t = ∑ k ∈ Finset.Ioc Y N, g k := by
    unfold S_w wPrime
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime <;> simp only [g, hk, ↓reduceIte, Bool.false_eq_true, dS_eq_wave]
  have hSer : ∀ M : ℕ, Binary13.q5.series M Binary13.q5.primeLog t = ∑ k ∈ Finset.range (M + 1), g k := by
    intro M
    unfold Binary13.q5.series Binary13.q5.primeLog
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime <;> simp [g, hk]
  have hsum := Finset.sum_range_add_sum_Ico g (Nat.add_le_add_right hYN 1)
  rw [Finset.Ico_add_one_add_one_eq_Ioc] at hsum
  rw [hS, hSer N, hSer Y]
  exact eq_sub_iff_add_eq'.mpr hsum

lemma minor_arc_sup_bound (θ₁ : ℝ) (hθ0 : 0 < θ₁) (hθ16 : 16 * θ₁ ≤ 1 / 1000) :
    ∃ N_min : ℕ, 1000 ≤ N_min ∧
      ∀ N : ℕ, N_min ≤ N →
        ∀ P : ℕ, 1 ≤ P → P ≤ N → (N : ℝ) ^ θ₁ / 2 ≤ (P : ℝ) →
          ∀ Y : ℕ, Y ≤ N →
            ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ Binary13.q5.arcs N P →
              ‖S_w ((Finset.Ioc Y N).filter Nat.Prime) t‖ ≤ (N : ℝ) ^ (1 - θ₁ / 4) := by
  obtain ⟨N_xr, hN_xr⟩ := Filter.eventually_atTop.1 Binary13.q5.aXR
  have h_log4 : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(θ₁ / 4)))
      Filter.atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by positivity : 0 < θ₁ / 4)).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.rpow_neg hN0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  obtain ⟨N_log, hN_log⟩ := Filter.eventually_atTop.1
    (h_log4.eventually_le_const (by positivity : 0 < (1 / 300000 : ℝ)))
  let N_min : ℕ := max (max N_xr N_log) 1000
  refine ⟨N_min, le_max_right _ _, ?_⟩
  intro N hN P hP1 hPN hP_lo Y hYN t ht hminor
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have h1 := hN_xr N (by omega) P hP1 hPN t ht hminor N le_rfl
  have h2 := hN_xr N (by omega) P hP1 hPN t ht hminor Y hYN
  have hsub : ‖S_w ((Finset.Ioc Y N).filter Nat.Prime) t‖ ≤
      100000 * (Real.log (N : ℝ)) ^ 4 * Binary13.q5.scale N P := by
    rw [S_w_eq_sub_series hYN t]
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  have hsqrtP : (N : ℝ) ^ (θ₁ / 2) / Real.sqrt 2 ≤ Real.sqrt (P : ℝ) := by
    have hh : (N : ℝ) ^ (θ₁ / 2) = Real.sqrt ((N : ℝ) ^ θ₁) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; congr 1; ring
    have hs : Real.sqrt ((N : ℝ) ^ θ₁ / 2) ≤ Real.sqrt (P : ℝ) := Real.sqrt_le_sqrt hP_lo
    rw [Real.sqrt_div (by positivity), ← hh] at hs
    exact hs
  have hscale_pos : 0 ≤ Binary13.q5.scale N P := by unfold Binary13.q5.scale; positivity
  have hterm1 : (N : ℝ) / Real.sqrt (P : ℝ) ≤ Real.sqrt 2 * (N : ℝ) ^ (1 - θ₁ / 2) := by
    have hdiv := div_le_div_of_nonneg_left hN0.le (by positivity) hsqrtP
    calc
      (N : ℝ) / Real.sqrt (P : ℝ) ≤ (N : ℝ) / ((N : ℝ) ^ (θ₁ / 2) / Real.sqrt 2) := hdiv
      _ = Real.sqrt 2 * ((N : ℝ) / (N : ℝ) ^ (θ₁ / 2)) := by rw [div_div_eq_mul_div]; ring
      _ = Real.sqrt 2 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (θ₁ / 2)) := by rw [Real.rpow_one]
      _ = Real.sqrt 2 * (N : ℝ) ^ (1 - θ₁ / 2) := by rw [← Real.rpow_sub hN0]
  have hterm2 : (N : ℝ) ^ (4 / 5 : ℝ) ≤ (N : ℝ) ^ (1 - θ₁ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hθ16])
  have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hscale_bd : Binary13.q5.scale N P ≤ 3 * (N : ℝ) ^ (1 - θ₁ / 2) := by
    unfold Binary13.q5.scale
    have hnp : 0 ≤ (N : ℝ) ^ (1 - θ₁ / 2) := by positivity
    have hrt2_mul : Real.sqrt 2 * (N : ℝ) ^ (1 - θ₁ / 2) ≤ 2 * (N : ℝ) ^ (1 - θ₁ / 2) :=
      mul_le_mul_of_nonneg_right hrt2 hnp
    linarith only [hterm1, hterm2, hrt2_mul]
  have hl_bd : (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(θ₁ / 4)) ≤ 1 / 300000 := hN_log N (by omega)
  have hl4_bd : 300000 * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ (θ₁ / 4) := by
    have hr := mul_le_mul_of_nonneg_right hl_bd (Real.rpow_nonneg hN0.le (θ₁ / 4))
    have hinv : (N : ℝ) ^ (-(θ₁ / 4)) * (N : ℝ) ^ (θ₁ / 4) = 1 := by
      rw [← Real.rpow_add hN0, neg_add_cancel, Real.rpow_zero]
    rw [mul_assoc, hinv, mul_one] at hr
    linarith only [hr]
  calc
    ‖S_w ((Finset.Ioc Y N).filter Nat.Prime) t‖
        ≤ 100000 * (Real.log (N : ℝ)) ^ 4 * Binary13.q5.scale N P := hsub
    _ ≤ 100000 * (Real.log (N : ℝ)) ^ 4 * (3 * (N : ℝ) ^ (1 - θ₁ / 2)) := by gcongr
    _ = (300000 * (Real.log (N : ℝ)) ^ 4) * (N : ℝ) ^ (1 - θ₁ / 2) := by ring
    _ ≤ (N : ℝ) ^ (θ₁ / 4) * (N : ℝ) ^ (1 - θ₁ / 2) := by gcongr
    _ = (N : ℝ) ^ (1 - θ₁ / 4) := by rw [← Real.rpow_add hN0]; congr 1; ring

lemma parseval_S_w (F : Finset ℕ) (N : ℕ) (hN : 1 ≤ N) (hF : ∀ p ∈ F, p ≤ N ∧ p.Prime) :
    (∫ t in (0 : ℝ)..1, ‖S_w F t‖ ^ 2) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hintC : (∫ t in (0 : ℝ)..1, ((‖S_w F t‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ p ∈ F, Real.log (p : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hconj : ∀ p ∈ F, star (wPrime p) = wPrime p := fun p _ => by
      unfold wPrime; exact Complex.conj_ofReal _
    have hexp : ∀ t : ℝ, ((‖S_w F t‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ F, ∑ q ∈ F, (wPrime p * wPrime q) *
          ePhase ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * t) := by
      intro t
      have hnorm2 : ((‖S_w F t‖ ^ 2 : ℝ) : ℂ) = S_w F t * star (S_w F t) := by
        change ((‖S_w F t‖ ^ 2 : ℝ) : ℂ) = S_w F t * (starRingEnd ℂ) (S_w F t)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hstar : star (S_w F t) = ∑ q ∈ F, wPrime q * ePhase (-(q : ℝ) * t) := by
        unfold S_w
        rw [star_sum]
        apply Finset.sum_congr rfl
        intro q hq
        rw [star_mul, hconj q hq, dS_eq_ePhase, ← ePhase_neg, neg_mul, mul_comm]
      rw [hnorm2, hstar]
      unfold S_w
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      rw [dS_eq_ePhase, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul,
        show (p : ℝ) * t - (q : ℝ) * t = (p : ℝ) * t + (-(q : ℝ) * t) by ring, ePhase_add]
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum (s := F)
      (f := fun p t => ∑ q ∈ F, (wPrime p * wPrime q) *
        ePhase ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * t))
      (fun p _ => (continuous_finsetSum F (fun q _ => continuous_const.mul
        (continuous_ePhase.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1)]
    have hinner : ∀ p ∈ F,
        (∫ t in (0 : ℝ)..1, ∑ q ∈ F, (wPrime p * wPrime q) *
          ePhase ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * t)) =
        ((Real.log (p : ℝ) ^ 2 : ℝ) : ℂ) := by
      intro p hp
      rw [intervalIntegral.integral_finsetSum (s := F)
        (f := fun q t => (wPrime p * wPrime q) *
          ePhase ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * t))
        (fun q _ => (continuous_const.mul
          (continuous_ePhase.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
      have hterm : ∀ q ∈ F,
          (∫ t in (0 : ℝ)..1, (wPrime p * wPrime q) *
            ePhase ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * t)) =
          if q = p then ((Real.log (p : ℝ) ^ 2 : ℝ) : ℂ) else 0 := by
        intro q _
        rw [intervalIntegral.integral_const_mul]
        have hmode := CX.fourier_mode ((p : ℤ) - (q : ℤ))
        have hiff : ((p : ℤ) - (q : ℤ) = 0) ↔ q = p := by omega
        simp_rw [ePhase_eq_Vv]
        rw [show (fun t : ℝ => OAI.Ostmann.Vv ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * t)) =
            (fun t : ℝ => OAI.Ostmann.Vv (((((p : ℤ) - (q : ℤ)) : ℤ) : ℝ) * t)) from rfl, hmode]
        by_cases hqp : q = p
        · subst hqp
          simp only [sub_self, ↓reduceIte, mul_one, wPrime]
          push_cast; ring
        · have hnz : (p : ℤ) - (q : ℤ) ≠ 0 := fun h => hqp (hiff.mp h)
          simp [hqp, hnz]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hp]
    rw [Finset.sum_congr rfl hinner]
    exact (Complex.ofReal_sum F _).symm
  have hre := congrArg Complex.re hintC
  rw [intervalIntegral.integral_ofReal] at hre
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsum_le : (∑ p ∈ F, Real.log (p : ℝ) ^ 2) ≤ (F.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    calc
      (∑ p ∈ F, Real.log (p : ℝ) ^ 2) ≤ ∑ _p ∈ F, Real.log (N : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro p hp
            have hp_le : p ≤ N := (hF p hp).1
            have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hF p hp).2.one_le
            have hlog_le : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast hp_le)
            exact pow_le_pow_left₀ (Real.log_nonneg hp1) hlog_le 2
      _ = (F.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
  have hcard_le : F.card ≤ N := by
    calc
      F.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (fun p hp =>
        Finset.mem_Icc.mpr ⟨(hF p hp).2.one_le, (hF p hp).1⟩)
      _ = N := by simp
  exact hsum_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg _))

lemma exception_full_integral_zero (F : Finset ℕ) (hFp : ∀ p ∈ F, p.Prime)
    {m : ℕ} (hno : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m) :
    (∫ t in (0 : ℝ)..1, S_w F t ^ 2 * dS (-(m : ℝ) * t)) = 0 := by
  have hexp : ∀ t : ℝ, S_w F t ^ 2 * dS (-(m : ℝ) * t) =
      ∑ p ∈ F, ∑ q ∈ F, (wPrime p * wPrime q) *
        ePhase ((((p + q : ℕ) : ℤ) - (m : ℤ) : ℤ) * t) := by
    intro t
    unfold S_w
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    rw [dS_eq_ePhase, dS_eq_ePhase, dS_eq_ePhase, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_add, show (((p : ℝ) + (q : ℝ) - (m : ℝ)) * t) =
        ((p : ℝ) * t + (q : ℝ) * t) + (-(m : ℝ) * t) by ring, ePhase_add, ePhase_add]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (s := F)
    (f := fun p t => ∑ q ∈ F, (wPrime p * wPrime q) *
      ePhase ((((p + q : ℕ) : ℤ) - (m : ℤ) : ℤ) * t))
    (fun p _ => (continuous_finsetSum F (fun q _ => continuous_const.mul
      (continuous_ePhase.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1)]
  apply Finset.sum_eq_zero
  intro p hp
  rw [intervalIntegral.integral_finsetSum (s := F)
    (f := fun q t => (wPrime p * wPrime q) *
      ePhase ((((p + q : ℕ) : ℤ) - (m : ℤ) : ℤ) * t))
    (fun q _ => (continuous_const.mul
      (continuous_ePhase.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
  apply Finset.sum_eq_zero
  intro q hq
  rw [intervalIntegral.integral_const_mul]
  have hne : ((p + q : ℕ) : ℤ) - (m : ℤ) ≠ 0 := by
    intro heq
    apply hno
    exact ⟨p, q, hFp p hp, hFp q hq, by omega⟩
  have hmode := CX.fourier_mode (((p + q : ℕ) : ℤ) - (m : ℤ))
  simp_rw [ePhase_eq_Vv]
  rw [hmode, if_neg hne, mul_zero]

set_option maxHeartbeats 4000000 in
lemma minor_arc_holder_bound (N P r : ℕ) (hr : 1 ≤ r) (E : Finset ℕ) (c_maj B_sup : ℝ)
    (hB0 : 0 ≤ B_sup) (hc0 : 0 < c_maj)
    (hno : ∀ m ∈ E, ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m)
    (hmaj : ∀ m ∈ E, c_maj * (N : ℝ) ≤
      (tB_w ((Finset.Ioc (N / 10) N).filter Nat.Prime) N P m).re)
    (hmin : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ Binary13.q5.arcs N P →
      ‖S_w ((Finset.Ioc (N / 10) N).filter Nat.Prime) t‖ ≤ B_sup) :
    (E.card : ℝ) * (c_maj * (N : ℝ)) ≤
      B_sup ^ (1 / (r : ℝ)) *
        (∫ t in (0 : ℝ)..1, ‖S_w ((Finset.Ioc (N / 10) N).filter Nat.Prime) t‖ ^ 2) ^
          (1 - 1 / (2 * (r : ℝ))) *
        (∫ t in (0 : ℝ)..1, ‖setExpSum E t‖ ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
  let F := (Finset.Ioc (N / 10) N).filter Nat.Prime
  let M : Set ℝ := Binary13.q5.arcs N P
  have hM : MeasurableSet M := Binary13.q5.Gw N P
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have htB_compl : ∀ m ∈ E, tB_w F N P m =
      - ∫ t in Set.Ioc (0 : ℝ) 1,
          Mᶜ.indicator (fun t => S_w F t ^ 2 * dS (-(m : ℝ) * t)) t := by
    intro m hm
    let gm : ℝ → ℂ := fun t => S_w F t ^ 2 * dS (-(m : ℝ) * t)
    have hgm_cont : Continuous gm :=
      ((continuous_S_w F).pow 2).mul (by unfold dS circleMap; fun_prop)
    have hgm_int : IntegrableOn gm (Set.Ioc (0 : ℝ) 1) :=
      (hgm_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have h1 : IntegrableOn (M.indicator gm) (Set.Ioc (0 : ℝ) 1) := hgm_int.indicator hM
    have h2 : IntegrableOn (Mᶜ.indicator gm) (Set.Ioc (0 : ℝ) 1) := hgm_int.indicator hM.compl
    have hzero : (∫ t in Set.Ioc (0 : ℝ) 1, gm t) = 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact exception_full_integral_zero F hFp (hno m hm)
    have hsplit : (∫ t in Set.Ioc (0 : ℝ) 1, gm t) =
        (∫ t in Set.Ioc (0 : ℝ) 1, M.indicator gm t) +
          ∫ t in Set.Ioc (0 : ℝ) 1, Mᶜ.indicator gm t := by
      rw [← integral_add h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
      by_cases ht : t ∈ M <;> simp [ht]
    have htB_eq : tB_w F N P m = ∫ t in Set.Ioc (0 : ℝ) 1, M.indicator gm t := by
      dsimp only [tB_w, M]
      exact intervalIntegral.integral_of_le zero_le_one
    rw [hzero] at hsplit
    rw [htB_eq]
    exact eq_neg_of_add_eq_zero_left hsplit.symm
  have hsum_tB : (∑ m ∈ E, tB_w F N P m) =
      - ∫ t in Set.Ioc (0 : ℝ) 1,
          Mᶜ.indicator (fun t => S_w F t ^ 2 * star (setExpSum E t)) t := by
    have h_ind_eq : ∀ t : ℝ,
        (∑ m ∈ E, Mᶜ.indicator (fun u => S_w F u ^ 2 * dS (-(m : ℝ) * u)) t) =
          Mᶜ.indicator (fun u => S_w F u ^ 2 * star (setExpSum E u)) t := by
      intro t
      by_cases ht : t ∈ M
      · simp [ht]
      · simp only [ht, Set.mem_compl_iff, not_false_eq_true, Set.indicator_of_mem]
        rw [← Finset.mul_sum]
        congr 1
        unfold setExpSum
        rw [star_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [dS_eq_ePhase, ← ePhase_neg, neg_mul]
    have hint_m : ∀ m ∈ E, IntegrableOn
        (Mᶜ.indicator (fun u => S_w F u ^ 2 * dS (-(m : ℝ) * u))) (Set.Ioc (0 : ℝ) 1) := by
      intro m _
      have hc : Continuous (fun u => S_w F u ^ 2 * dS (-(m : ℝ) * u)) :=
        ((continuous_S_w F).pow 2).mul (by unfold dS circleMap; fun_prop)
      exact ((hc.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).indicator hM.compl
    rw [Finset.sum_congr rfl htB_compl, Finset.sum_neg_distrib, ← integral_finsetSum E hint_m]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc (fun t _ => h_ind_eq t)
  have hmaj_norm : (E.card : ℝ) * (c_maj * (N : ℝ)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1, Mᶜ.indicator (fun u => ‖S_w F u‖ ^ 2 * ‖setExpSum E u‖) t := by
    have hcE : (E.card : ℝ) * (c_maj * (N : ℝ)) ≤ (∑ m ∈ E, tB_w F N P m).re := by
      calc
        (E.card : ℝ) * (c_maj * (N : ℝ)) = ∑ _m ∈ E, (c_maj * (N : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ ∑ m ∈ E, (tB_w F N P m).re := Finset.sum_le_sum (fun m hm => hmaj m hm)
        _ = (∑ m ∈ E, tB_w F N P m).re := (Complex.re_sum _ _).symm
    have hnorm_le : ‖∑ m ∈ E, tB_w F N P m‖ ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, Mᶜ.indicator (fun u => ‖S_w F u‖ ^ 2 * ‖setExpSum E u‖) t := by
      rw [hsum_tB, norm_neg]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h_int_rhs : IntegrableOn
          (Mᶜ.indicator (fun u => ‖S_w F u‖ ^ 2 * ‖setExpSum E u‖)) (Set.Ioc (0 : ℝ) 1) := by
        have hc : Continuous (fun u => ‖S_w F u‖ ^ 2 * ‖setExpSum E u‖) :=
          ((continuous_S_w F).norm.pow 2).mul (continuous_setExpSum E).norm
        exact ((hc.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).indicator hM.compl
      have h_int_lhs : IntegrableOn
          (fun t => ‖Mᶜ.indicator (fun u => S_w F u ^ 2 * star (setExpSum E u)) t‖)
          (Set.Ioc (0 : ℝ) 1) := by
        have hc : Continuous (fun u => S_w F u ^ 2 * star (setExpSum E u)) :=
          ((continuous_S_w F).pow 2).mul (continuous_star.comp (continuous_setExpSum E))
        exact (((hc.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).indicator hM.compl).norm
      refine setIntegral_mono_on h_int_lhs h_int_rhs measurableSet_Ioc (fun t _ => ?_)
      by_cases ht : t ∈ M
      · simp [ht]
      · simp [ht, norm_mul, norm_pow, norm_star]
    exact hcE.trans ((Complex.re_le_norm _).trans hnorm_le)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let q : ℝ := 2 * (r : ℝ)
  let p : ℝ := q / (q - 1)
  have hq_gt1 : 1 < q := by dsimp [q]; linarith only [hr1]
  have hp_gt1 : 1 < p := by
    dsimp [p]
    rw [one_lt_div (by linarith only [hq_gt1])]
    linarith only [hq_gt1]
  have hp_pos : 0 < p := by linarith only [hp_gt1]
  have hq_pos : 0 < q := by linarith only [hq_gt1]
  have hp_inv_eq : 1 / p = 1 - 1 / (2 * (r : ℝ)) := by
    dsimp [p, q]; field_simp
  have hp_inv_pos : 0 < 1 / p := by positivity
  have hpq : Real.HolderConjugate p q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt1, ?_⟩
    simp only [← one_div]
    rw [hp_inv_eq]
    dsimp [q]; ring
  let f : ℝ → ℝ := fun t => (‖S_w F t‖ ^ 2) ^ (1 / p)
  let g : ℝ → ℝ := fun t => ‖setExpSum E t‖
  have hf_cont : Continuous f :=
    ((continuous_S_w F).norm.pow 2).rpow_const (fun _ => Or.inr hp_inv_pos.le)
  have hg_cont : Continuous g := (continuous_setExpSum E).norm
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Mᶜ.indicator (fun u => ‖S_w F u‖ ^ 2 * ‖setExpSum E u‖) t ≤
        B_sup ^ (1 / (r : ℝ)) * (f t * g t) := by
    intro t ht
    by_cases htM : t ∈ M
    · simp only [htM, Set.mem_compl_iff, not_true_eq_false, not_false_eq_true, Set.indicator_of_notMem]
      exact mul_nonneg (Real.rpow_nonneg hB0 _) (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (norm_nonneg _))
    · simp only [htM, Set.mem_compl_iff, not_false_eq_true, Set.indicator_of_mem]
      have hSw_bd : ‖S_w F t‖ ≤ B_sup := hmin t (Set.Ioc_subset_Icc_self ht) htM
      have hB_r : ‖S_w F t‖ ^ (1 / (r : ℝ)) ≤ B_sup ^ (1 / (r : ℝ)) :=
        Real.rpow_le_rpow (norm_nonneg _) hSw_bd (by positivity)
      have hfac : ‖S_w F t‖ ^ 2 = ‖S_w F t‖ ^ (1 / (r : ℝ)) * f t := by
        by_cases hz : ‖S_w F t‖ = 0
        · dsimp [f]
          rw [hz, sq, zero_mul, Real.zero_rpow (by positivity : (1 / (r : ℝ)) ≠ 0), zero_mul]
        · have hpos : 0 < ‖S_w F t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
          dsimp [f]
          rw [show ‖S_w F t‖ ^ 2 = ‖S_w F t‖ ^ (2 : ℝ) from (Real.rpow_two _).symm,
            ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
          congr 1
          rw [hp_inv_eq]
          field_simp; ring
      rw [hfac, mul_assoc]
      exact mul_le_mul_of_nonneg_right hB_r
        (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (norm_nonneg _))
  have h_int_ind : IntegrableOn
      (Mᶜ.indicator (fun u => ‖S_w F u‖ ^ 2 * ‖setExpSum E u‖)) (Set.Ioc (0 : ℝ) 1) := by
    have hc : Continuous (fun u => ‖S_w F u‖ ^ 2 * ‖setExpSum E u‖) :=
      ((continuous_S_w F).norm.pow 2).mul hg_cont
    exact ((hc.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).indicator hM.compl
  have h_int_fg : IntegrableOn (fun t => B_sup ^ (1 / (r : ℝ)) * (f t * g t)) (Set.Ioc (0 : ℝ) 1) :=
    ((continuous_const.mul (hf_cont.mul hg_cont)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have h_elim : (E.card : ℝ) * (c_maj * (N : ℝ)) ≤
      B_sup ^ (1 / (r : ℝ)) * ∫ t in Set.Ioc (0 : ℝ) 1, f t * g t := by
    refine hmaj_norm.trans ((setIntegral_mono_on h_int_ind h_int_fg measurableSet_Ioc hpt).trans_eq ?_)
    exact integral_const_mul _ _
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hf_mem : MemLp f (ENNReal.ofReal p) μ :=
    MemLp.of_bound hf_cont.aestronglyMeasurable Cf
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => hCf t (Set.Ioc_subset_Icc_self ht)))
  have hg_mem : MemLp g (ENNReal.ofReal q) μ :=
    MemLp.of_bound hg_cont.aestronglyMeasurable Cg
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => hCg t (Set.Ioc_subset_Icc_self ht)))
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (Filter.Eventually.of_forall (fun t => Real.rpow_nonneg (sq_nonneg _) _))
    (Filter.Eventually.of_forall (fun t => norm_nonneg _)) hf_mem hg_mem
  have hfp_eq : (∫ t in Set.Ioc (0 : ℝ) 1, f t ^ p) = ∫ t in (0 : ℝ)..1, ‖S_w F t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
    dsimp [f]
    rw [← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hgq_eq : (∫ t in Set.Ioc (0 : ℝ) 1, g t ^ q) = ∫ t in (0 : ℝ)..1, ‖setExpSum E t‖ ^ (2 * r) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
    dsimp [g, q]
    rw [show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hq_inv_eq : 1 / q = 1 / (2 * (r : ℝ)) := rfl
  change (∫ t in Set.Ioc (0 : ℝ) 1, f t * g t) ≤
      (∫ t in Set.Ioc (0 : ℝ) 1, f t ^ p) ^ (1 / p) *
        (∫ t in Set.Ioc (0 : ℝ) 1, g t ^ q) ^ (1 / q) at hholder
  rw [hfp_eq, hgq_eq, hp_inv_eq, hq_inv_eq] at hholder
  calc
    (E.card : ℝ) * (c_maj * (N : ℝ))
        ≤ B_sup ^ (1 / (r : ℝ)) * ∫ t in Set.Ioc (0 : ℝ) 1, f t * g t := h_elim
    _ ≤ B_sup ^ (1 / (r : ℝ)) *
          ((∫ t in (0 : ℝ)..1, ‖S_w F t‖ ^ 2) ^ (1 - 1 / (2 * (r : ℝ))) *
            (∫ t in (0 : ℝ)..1, ‖setExpSum E t‖ ^ (2 * r)) ^ (1 / (2 * (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hB0 _)
    _ = B_sup ^ (1 / (r : ℝ)) *
          (∫ t in (0 : ℝ)..1, ‖S_w F t‖ ^ 2) ^ (1 - 1 / (2 * (r : ℝ))) *
          (∫ t in (0 : ℝ)..1, ‖setExpSum E t‖ ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by ring

end MinorArcs

section MainAssembly

open Finset Real Complex MeasureTheory Set Filter Topology
open scoped BigOperators Classical Interval

private lemma dyadic_Ioc_cover (M J : ℕ) :
    ∀ n : ℕ, M / 2 ^ J < n → n ≤ M →
      ∃ j < J, (M / 2 ^ j) / 2 < n ∧ n ≤ M / 2 ^ j := by
  induction J with
  | zero =>
    intro n hlo hhi
    simp only [pow_zero, Nat.div_one] at hlo hhi
    omega
  | succ J ih =>
    intro n hlo hhi
    by_cases htop : M / 2 ^ J < n
    · obtain ⟨j, hj, h1, h2⟩ := ih n htop hhi
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    · have hle : n ≤ M / 2 ^ J := le_of_not_gt htop
      have hpow : M / 2 ^ (J + 1) = (M / 2 ^ J) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      refine ⟨J, Nat.lt_succ_self J, ?_, hle⟩
      have hn : M / 2 ^ (J + 1) < n := hlo
      rw [hpow] at hn
      exact hn

set_option maxHeartbeats 4000000 in
private lemma block_exception_bound
    (b k m j r N_thresh N_maj N_min N_log2 : ℕ) (θ₁ α : ℝ)
    (hb : 2 ≤ b) (hr : 1 ≤ r) (hθ0 : 0 < θ₁) (hθ16 : 16 * θ₁ ≤ 1 / 1000)
    (hα_def : α = θ₁ / (16 * (r : ℝ)))
    (hr_rho : 1 + 2 * (b : ℝ) ^ 2 * (1 - 1 / (4 * (b : ℝ) ^ 7)) ^ (2 * r) ≤ (b : ℝ) ^ (θ₁ / 8))
    (hmaj_N : ∀ N : ℕ, N_maj ≤ N →
      ∃ P : ℕ, 1 ≤ P ∧ (P : ℝ) ≤ (N : ℝ) ^ (4 * θ₁) ∧ (N : ℝ) ^ θ₁ / 2 ≤ (P : ℝ) ∧
        ∃ c_maj : ℝ, (N : ℝ) ^ (-α) ≤ c_maj ∧
          ∀ s : ℕ, N / 2 < s → s ≤ N → Even s →
            c_maj * (N : ℝ) ≤ (tB_w ((Finset.Ioc (N / 10) N).filter Nat.Prime) N P s).re)
    (hmin_N : ∀ N : ℕ, N_min ≤ N →
      ∀ P : ℕ, 1 ≤ P → P ≤ N → (N : ℝ) ^ θ₁ / 2 ≤ (P : ℝ) →
        ∀ Y : ℕ, Y ≤ N →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ Binary13.q5.arcs N P →
            ‖S_w ((Finset.Ioc Y N).filter Nat.Prime) t‖ ≤ (N : ℝ) ^ (1 - θ₁ / 4))
    (hlog_N : ∀ N : ℕ, N_log2 ≤ N → (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ α)
    (hNt_max : max (max N_maj N_min) (max N_log2 1000) ≤ N_thresh)
    (hm_le : m ≤ k) (hmbig : 4 * b * N_thresh < b ^ m) (hj : 2 ^ j ≤ 2 * b)
    (D : ℕ → Finset ℕ) (hD : GoodAlphabet b k D) :
    let E_all := (digitBox b k D).filter
      (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n))
    let N_j := b ^ m / 2 ^ j
    let E_mj := (E_all.filter (fun n => n < b ^ m)).filter (fun n => N_j / 2 < n ∧ n ≤ N_j)
    (E_mj.card : ℝ) ≤ 32 * (b : ℝ) ^ 3 * ((digitBox b m D).card : ℝ) ^ (1 - α) := by
  intro E_all N_j E_mj
  have hDm : GoodAlphabet b m D := fun i hi => hD i (lt_of_lt_of_le hi hm_le)
  have hb0 : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  have hb2r : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h2j0 : 0 < 2 ^ j := pow_pos (by decide) j
  have hbm_pos : 0 < b ^ m := pow_pos hb0 m
  have hNj_ge : N_thresh ≤ N_j := by
    dsimp [N_j]
    rw [Nat.le_div_iff_mul_le h2j0]
    have hmul : N_thresh * 2 ^ j ≤ N_thresh * (2 * b) := Nat.mul_le_mul_left N_thresh hj
    have hle4 : N_thresh * (2 * b) ≤ 4 * b * N_thresh := by nlinarith
    exact hmul.trans (hle4.trans hmbig.le)
  have hNt1000 : 1000 ≤ N_thresh := ((le_max_right _ _).trans (le_max_right _ _)).trans hNt_max
  have hNj_1000 : 1000 ≤ N_j := hNt1000.trans hNj_ge
  have hNj_pos : (0 : ℝ) < N_j := by exact_mod_cast (by omega : 0 < N_j)
  have hNj1 : (1 : ℝ) ≤ N_j := by exact_mod_cast (by omega : 1 ≤ N_j)
  have hNj_le_bm : N_j ≤ b ^ m := Nat.div_le_self _ _
  have hbm_le_Nj : b ^ m ≤ 4 * b * N_j := by
    have hlt := Nat.lt_mul_div_succ (b ^ m) h2j0
    change b ^ m < 2 ^ j * (N_j + 1) at hlt
    have h1 : 2 ^ j * (N_j + 1) ≤ (2 * b) * (2 * N_j) :=
      Nat.mul_le_mul hj (by omega)
    nlinarith only [hlt, h1]
  have hNj_maj : N_maj ≤ N_j := (((le_max_left _ _).trans (le_max_left _ _)).trans hNt_max).trans hNj_ge
  have hNj_min : N_min ≤ N_j := (((le_max_right _ _).trans (le_max_left _ _)).trans hNt_max).trans hNj_ge
  have hNj_log2 : N_log2 ≤ N_j := (((le_max_left _ _).trans (le_max_right _ _)).trans hNt_max).trans hNj_ge
  obtain ⟨P, hP1, hP_le, hP_lo, c_maj, hcmaj_lo, hmaj_m⟩ := hmaj_N N_j hNj_maj
  have hP_le_Nj : (P : ℝ) ≤ N_j :=
    hP_le.trans ((Real.rpow_le_rpow_of_exponent_le hNj1 (by linarith only [hθ16])).trans_eq (Real.rpow_one _))
  have hP_le_nat : P ≤ N_j := by exact_mod_cast hP_le_Nj
  have hmin_t := hmin_N N_j hNj_min P hP1 hP_le_nat hP_lo (N_j / 10) (Nat.div_le_self _ _)
  have hno : ∀ s ∈ E_mj, ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = s := fun s hs =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).2.2
  have hmaj_E : ∀ s ∈ E_mj, c_maj * (N_j : ℝ) ≤
      (tB_w ((Finset.Ioc (N_j / 10) N_j).filter Nat.Prime) N_j P s).re := fun s hs => by
    have h1 := Finset.mem_filter.mp hs
    have h2 := Finset.mem_filter.mp h1.1
    have h3 := Finset.mem_filter.mp h2.1
    exact hmaj_m s h1.2.1 h1.2.2 h3.2.1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hα0 : 0 < α := by rw [hα_def]; positivity
  have hα_lt1 : α < 1 := by
    rw [hα_def]
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hden : 16 ≤ 16 * (r : ℝ) := by linarith only [hr1]
    have hle : θ₁ / (16 * (r : ℝ)) ≤ θ₁ / 16 := div_le_div_of_nonneg_left hθ0.le (by norm_num) hden
    linarith only [hle, hθ16]
  have hc_pos : 0 < c_maj := lt_of_lt_of_le (Real.rpow_pos_of_pos hNj_pos _) hcmaj_lo
  have hholder := minor_arc_holder_bound N_j P r hr E_mj c_maj ((N_j : ℝ) ^ (1 - θ₁ / 4))
    (Real.rpow_nonneg hNj_pos.le _) hc_pos hno hmaj_E hmin_t
  have hsub_box : E_mj ⊆ digitBox b m D := by
    intro s hs
    have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
    have h2 := Finset.mem_filter.mp h1.1
    exact digitBox_filter_lt_subset hm_le (Finset.mem_filter.mpr ⟨h2.1, h1.2⟩)
  have hmom_sub := integral_setExpSum_subset_pow_le hsub_box r
  have hmom_box := integral_setExpSum_digitBox_pow_le hb hDm (r := r)
  have hbox_pos : (0 : ℝ) < (digitBox b m D).card := by
    have := two_pow_le_card_digitBox hb hDm
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    exact_mod_cast lt_of_lt_of_le (by omega) this
  have hbox_ge1 : (1 : ℝ) ≤ (digitBox b m D).card := by
    have := two_pow_le_card_digitBox hb hDm
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    exact_mod_cast hpow.trans this
  have hbox_le_bm : ((digitBox b m D).card : ℝ) ≤ (b : ℝ) ^ m := by
    exact_mod_cast (card_digitBox_le_pow (b := b) (k := m) (D := D))
  have hSw_int : (∫ t in (0 : ℝ)..1, ‖S_w ((Finset.Ioc (N_j / 10) N_j).filter Nat.Prime) t‖ ^ 2) ≤
      (N_j : ℝ) ^ (1 + α) := by
    have hp := parseval_S_w ((Finset.Ioc (N_j / 10) N_j).filter Nat.Prime) N_j (by omega)
      (fun p hp => ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩)
    have hl := hlog_N N_j hNj_log2
    calc
      _ ≤ (N_j : ℝ) * (Real.log (N_j : ℝ)) ^ 2 := hp
      _ ≤ (N_j : ℝ) * (N_j : ℝ) ^ α := mul_le_mul_of_nonneg_left hl hNj_pos.le
      _ = (N_j : ℝ) ^ (1 + α) := by
            rw [Real.rpow_add hNj_pos, Real.rpow_one]
  have hSw_int_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖S_w ((Finset.Ioc (N_j / 10) N_j).filter Nat.Prime) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hSw_pow : (∫ t in (0 : ℝ)..1, ‖S_w ((Finset.Ioc (N_j / 10) N_j).filter Nat.Prime) t‖ ^ 2) ^
      (1 - 1 / (2 * (r : ℝ))) ≤ (N_j : ℝ) ^ ((1 + α) * (1 - 1 / (2 * (r : ℝ)))) := by
    have hexp0 : 0 ≤ 1 - 1 / (2 * (r : ℝ)) := by
      have : 1 / (2 * (r : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * r)) (by positivity)
      linarith only [this]
    calc
      _ ≤ ((N_j : ℝ) ^ (1 + α)) ^ (1 - 1 / (2 * (r : ℝ))) := Real.rpow_le_rpow hSw_int_nn hSw_int hexp0
      _ = (N_j : ℝ) ^ ((1 + α) * (1 - 1 / (2 * (r : ℝ)))) := by rw [← Real.rpow_mul hNj_pos.le]
  have hBsup_pow : ((N_j : ℝ) ^ (1 - θ₁ / 4)) ^ (1 / (r : ℝ)) = (N_j : ℝ) ^ ((1 - θ₁ / 4) / (r : ℝ)) := by
    rw [← Real.rpow_mul hNj_pos.le, mul_one_div]
  have hE_int_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖setExpSum E_mj t‖ ^ (2 * r) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => pow_nonneg (norm_nonneg _) _)
  have hρ_pos : 0 < 1 - 1 / (4 * (b : ℝ) ^ 7) := by
    have : (1 : ℝ) ≤ 4 * (b : ℝ) ^ 7 := by
      have : (1 : ℝ) ≤ (b : ℝ) ^ 7 := one_le_pow₀ (by linarith only [hb2r])
      linarith only [this]
    have hdiv : 1 / (4 * (b : ℝ) ^ 7) ≤ 1 / 4 := by
      have : 4 ≤ 4 * (b : ℝ) ^ 7 := by
        have : (1 : ℝ) ≤ (b : ℝ) ^ 7 := one_le_pow₀ (by linarith only [hb2r])
        linarith only [this]
      exact one_div_le_one_div_of_le (by norm_num) this
    linarith only [hdiv]
  have hbm_pow_bd : (2 * (b : ℝ) * ((digitBox b m D).card : ℝ) ^ (2 * r) * ((b : ℝ) ^ m)⁻¹ *
      (1 + 2 * (b : ℝ) ^ 2 * (1 - 1 / (4 * (b : ℝ) ^ 7)) ^ (2 * r)) ^ m) ^ (1 / (2 * (r : ℝ))) ≤
      (2 * (b : ℝ)) * ((digitBox b m D).card : ℝ) *
        (N_j : ℝ) ^ (-(1 / (2 * (r : ℝ)))) * ((4 * (b : ℝ)) ^ α * (N_j : ℝ) ^ α) := by
    have hbm_rpos : (0 : ℝ) < (b : ℝ) ^ m := by positivity
    have h1_nn : 0 ≤ 1 + 2 * (b : ℝ) ^ 2 * (1 - 1 / (4 * (b : ℝ) ^ 7)) ^ (2 * r) := by positivity
    have hcard_rpow : (((digitBox b m D).card : ℝ) ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) =
        (digitBox b m D).card := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbox_pos.le,
        show ((2 * r : ℕ) : ℝ) * (1 / (2 * (r : ℝ))) = 1 by push_cast; field_simp [hr0.ne'],
        Real.rpow_one]
    have h2b_le : (2 * (b : ℝ)) ^ (1 / (2 * (r : ℝ))) ≤ 2 * (b : ℝ) := by
      have h2b1 : (1 : ℝ) ≤ 2 * (b : ℝ) := by linarith only [hb2r]
      have hexp : 1 / (2 * (r : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * r)) (by positivity)
      calc
        (2 * (b : ℝ)) ^ (1 / (2 * (r : ℝ))) ≤ (2 * (b : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2b1 hexp
        _ = 2 * (b : ℝ) := Real.rpow_one _
    have hbm_inv : (((b : ℝ) ^ m)⁻¹) ^ (1 / (2 * (r : ℝ))) ≤ (N_j : ℝ) ^ (-(1 / (2 * (r : ℝ)))) := by
      rw [Real.inv_rpow hbm_rpos.le, ← Real.rpow_neg hbm_rpos.le]
      exact Real.rpow_le_rpow_of_nonpos hNj_pos (by exact_mod_cast hNj_le_bm) (neg_nonpos.mpr (by positivity))
    have hrho_term : ((1 + 2 * (b : ℝ) ^ 2 * (1 - 1 / (4 * (b : ℝ) ^ 7)) ^ (2 * r)) ^ m) ^
        (1 / (2 * (r : ℝ))) ≤ (4 * (b : ℝ)) ^ α * (N_j : ℝ) ^ α := by
      have hpow_m : (1 + 2 * (b : ℝ) ^ 2 * (1 - 1 / (4 * (b : ℝ) ^ 7)) ^ (2 * r)) ^ m ≤
          ((b : ℝ) ^ (θ₁ / 8)) ^ m := pow_le_pow_left₀ h1_nn hr_rho m
      have hpow_eq : ((b : ℝ) ^ (θ₁ / 8)) ^ m = ((b : ℝ) ^ m) ^ (θ₁ / 8) := by
        rw [← Real.rpow_natCast ((b : ℝ) ^ (θ₁ / 8)), ← Real.rpow_mul hbr.le, mul_comm (θ₁ / 8),
          Real.rpow_mul hbr.le, Real.rpow_natCast]
      have hrp : (((b : ℝ) ^ m) ^ (θ₁ / 8)) ^ (1 / (2 * (r : ℝ))) = ((b : ℝ) ^ m) ^ α := by
        rw [← Real.rpow_mul hbm_rpos.le, hα_def]
        congr 1; ring
      have hbm_Nj : ((b : ℝ) ^ m) ^ α ≤ (4 * (b : ℝ) * (N_j : ℝ)) ^ α :=
        Real.rpow_le_rpow hbm_rpos.le (by exact_mod_cast hbm_le_Nj) hα0.le
      calc
        _ ≤ (((b : ℝ) ^ (θ₁ / 8)) ^ m) ^ (1 / (2 * (r : ℝ))) :=
              Real.rpow_le_rpow (pow_nonneg h1_nn m) hpow_m (by positivity)
        _ = ((b : ℝ) ^ m) ^ α := by rw [hpow_eq, hrp]
        _ ≤ (4 * (b : ℝ) * (N_j : ℝ)) ^ α := hbm_Nj
        _ = (4 * (b : ℝ)) ^ α * (N_j : ℝ) ^ α := Real.mul_rpow (by positivity) hNj_pos.le
    rw [Real.mul_rpow (by positivity) (pow_nonneg h1_nn m),
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hbm_rpos.le),
      Real.mul_rpow (by positivity) (pow_nonneg (Nat.cast_nonneg _) _),
      hcard_rpow]
    exact mul_le_mul (mul_le_mul (mul_le_mul h2b_le le_rfl hbox_pos.le (by positivity))
      hbm_inv (by positivity) (by positivity)) hrho_term (by positivity) (by positivity)
  have hE_pow : (∫ t in (0 : ℝ)..1, ‖setExpSum E_mj t‖ ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) ≤
      (2 * (b : ℝ)) * ((digitBox b m D).card : ℝ) *
        (N_j : ℝ) ^ (-(1 / (2 * (r : ℝ)))) * ((4 * (b : ℝ)) ^ α * (N_j : ℝ) ^ α) :=
    (Real.rpow_le_rpow hE_int_nn (hmom_sub.trans hmom_box) (by positivity)).trans hbm_pow_bd
  have hLHS : (E_mj.card : ℝ) * (N_j : ℝ) ^ (1 - α) ≤ (E_mj.card : ℝ) * (c_maj * (N_j : ℝ)) := by
    have h1 : (N_j : ℝ) ^ (1 - α) ≤ c_maj * (N_j : ℝ) := by
      calc
        (N_j : ℝ) ^ (1 - α) = (N_j : ℝ) ^ (-α) * (N_j : ℝ) := by
              rw [show (1 - α : ℝ) = -α + 1 by ring, Real.rpow_add hNj_pos, Real.rpow_one]
        _ ≤ c_maj * (N_j : ℝ) := mul_le_mul_of_nonneg_right hcmaj_lo hNj_pos.le
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hexp_total : ((1 - θ₁ / 4) / (r : ℝ)) + ((1 + α) * (1 - 1 / (2 * (r : ℝ)))) +
      (-(1 / (2 * (r : ℝ)))) + α ≤ (1 - α) - α := by
    have hθ4r : θ₁ / 4 / (r : ℝ) = 4 * α := by rw [hα_def]; field_simp [hr0.ne']; ring
    have hterm : (1 - θ₁ / 4) / (r : ℝ) = 1 / (r : ℝ) - 4 * α := by
      rw [sub_div, hθ4r]
    have hr_cancel : 1 / (r : ℝ) - 1 / (2 * (r : ℝ)) - 1 / (2 * (r : ℝ)) = 0 := by
      field_simp [hr0.ne']; ring
    have hexp_eq : ((1 - θ₁ / 4) / (r : ℝ)) + ((1 + α) * (1 - 1 / (2 * (r : ℝ)))) +
        (-(1 / (2 * (r : ℝ)))) + α =
        ((1 - α) - α) - α * (1 / (2 * (r : ℝ))) := by
      rw [hterm]
      linear_combination hr_cancel
    have hex : α * (1 / (2 * (r : ℝ))) ≥ 0 := by positivity
    linarith only [hexp_eq, hex]
  have hrpow_combine : (N_j : ℝ) ^ ((1 - θ₁ / 4) / (r : ℝ)) *
      (N_j : ℝ) ^ ((1 + α) * (1 - 1 / (2 * (r : ℝ)))) *
      (N_j : ℝ) ^ (-(1 / (2 * (r : ℝ)))) * (N_j : ℝ) ^ α ≤ (N_j : ℝ) ^ (1 - α) * (N_j : ℝ) ^ (-α) := by
    rw [← Real.rpow_add hNj_pos, ← Real.rpow_add hNj_pos, ← Real.rpow_add hNj_pos, ← Real.rpow_add hNj_pos]
    exact Real.rpow_le_rpow_of_exponent_le hNj1 (by linarith only [hexp_total])
  have hRHS_comb : ((N_j : ℝ) ^ (1 - θ₁ / 4)) ^ (1 / (r : ℝ)) *
        (∫ t in (0 : ℝ)..1, ‖S_w ((Finset.Ioc (N_j / 10) N_j).filter Nat.Prime) t‖ ^ 2) ^
          (1 - 1 / (2 * (r : ℝ))) *
        (∫ t in (0 : ℝ)..1, ‖setExpSum E_mj t‖ ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) ≤
      (2 * (b : ℝ)) * (4 * (b : ℝ)) ^ α * ((digitBox b m D).card : ℝ) *
        ((N_j : ℝ) ^ (1 - α) * (N_j : ℝ) ^ (-α)) := by
    have hB_pow : ((N_j : ℝ) ^ (1 - θ₁ / 4)) ^ (1 / (r : ℝ)) = (N_j : ℝ) ^ ((1 - θ₁ / 4) / (r : ℝ)) :=
      hBsup_pow
    have hstep := mul_le_mul (mul_le_mul hB_pow.le hSw_pow (Real.rpow_nonneg hSw_int_nn _) (by positivity)) hE_pow
      (Real.rpow_nonneg hE_int_nn _) (by positivity)
    calc
      _ ≤ (N_j : ℝ) ^ ((1 - θ₁ / 4) / (r : ℝ)) * (N_j : ℝ) ^ ((1 + α) * (1 - 1 / (2 * (r : ℝ)))) *
            ((2 * (b : ℝ)) * ((digitBox b m D).card : ℝ) *
              (N_j : ℝ) ^ (-(1 / (2 * (r : ℝ)))) * ((4 * (b : ℝ)) ^ α * (N_j : ℝ) ^ α)) := hstep
      _ = (2 * (b : ℝ)) * (4 * (b : ℝ)) ^ α * ((digitBox b m D).card : ℝ) *
            ((N_j : ℝ) ^ ((1 - θ₁ / 4) / (r : ℝ)) * (N_j : ℝ) ^ ((1 + α) * (1 - 1 / (2 * (r : ℝ)))) *
              (N_j : ℝ) ^ (-(1 / (2 * (r : ℝ)))) * (N_j : ℝ) ^ α) := by ring
      _ ≤ (2 * (b : ℝ)) * (4 * (b : ℝ)) ^ α * ((digitBox b m D).card : ℝ) *
            ((N_j : ℝ) ^ (1 - α) * (N_j : ℝ) ^ (-α)) := by gcongr
  have hmain_nj : (E_mj.card : ℝ) * (N_j : ℝ) ^ (1 - α) ≤
      ((2 * (b : ℝ)) * (4 * (b : ℝ)) ^ α * ((digitBox b m D).card : ℝ) * (N_j : ℝ) ^ (-α)) *
        (N_j : ℝ) ^ (1 - α) := by
    have hcomb := (hLHS.trans hholder).trans hRHS_comb
    linarith only [hcomb]
  have hNj_neg_bd : (N_j : ℝ) ^ (-α) ≤ (4 * (b : ℝ)) ^ α * ((digitBox b m D).card : ℝ) ^ (-α) := by
    have hbm_neg : ((b : ℝ) ^ m) ^ (-α) ≤ ((digitBox b m D).card : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hbox_pos hbox_le_bm (neg_nonpos.mpr hα0.le)
    have hNj_neg : (N_j : ℝ) ^ (-α) ≤ (4 * (b : ℝ)) ^ α * ((b : ℝ) ^ m) ^ (-α) := by
      have h1 : (b : ℝ) ^ m ≤ (4 * (b : ℝ)) * (N_j : ℝ) := by exact_mod_cast hbm_le_Nj
      have h2 : ((b : ℝ) ^ m) ^ α ≤ (4 * (b : ℝ)) ^ α * (N_j : ℝ) ^ α := by
        rw [← Real.mul_rpow (by positivity) hNj_pos.le]
        exact Real.rpow_le_rpow (by positivity) h1 hα0.le
      have hinv1 : (N_j : ℝ) ^ (-α) * (N_j : ℝ) ^ α = 1 := by
        rw [← Real.rpow_add hNj_pos, neg_add_cancel, Real.rpow_zero]
      have hinv2 : ((b : ℝ) ^ m) ^ α * ((b : ℝ) ^ m) ^ (-α) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      calc
        (N_j : ℝ) ^ (-α) = (N_j : ℝ) ^ (-α) * (((b : ℝ) ^ m) ^ α * ((b : ℝ) ^ m) ^ (-α)) := by
              rw [hinv2, mul_one]
        _ ≤ (N_j : ℝ) ^ (-α) * ((4 * (b : ℝ)) ^ α * (N_j : ℝ) ^ α * ((b : ℝ) ^ m) ^ (-α)) := by
              gcongr
        _ = (4 * (b : ℝ)) ^ α * ((b : ℝ) ^ m) ^ (-α) * ((N_j : ℝ) ^ (-α) * (N_j : ℝ) ^ α) := by ring
        _ = (4 * (b : ℝ)) ^ α * ((b : ℝ) ^ m) ^ (-α) := by rw [hinv1, mul_one]
    exact hNj_neg.trans (mul_le_mul_of_nonneg_left hbm_neg (by positivity))
  have hcard_mul : (E_mj.card : ℝ) ≤
      (2 * (b : ℝ)) * (4 * (b : ℝ)) ^ α * ((digitBox b m D).card : ℝ) * (N_j : ℝ) ^ (-α) :=
    le_of_mul_le_mul_right hmain_nj (Real.rpow_pos_of_pos hNj_pos _)
  have h4b_le : (4 * (b : ℝ)) ^ α ≤ 4 * (b : ℝ) := by
    have h4b1 : (1 : ℝ) ≤ 4 * (b : ℝ) := by linarith only [hb2r]
    calc
      (4 * (b : ℝ)) ^ α ≤ (4 * (b : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h4b1 hα_lt1.le
      _ = 4 * (b : ℝ) := Real.rpow_one _
  have hbox_comb : ((digitBox b m D).card : ℝ) * ((digitBox b m D).card : ℝ) ^ (-α) =
      ((digitBox b m D).card : ℝ) ^ (1 - α) := by
    rw [show (1 - α : ℝ) = 1 + (-α) by ring, Real.rpow_add hbox_pos, Real.rpow_one]
  calc
    (E_mj.card : ℝ)
        ≤ (2 * (b : ℝ)) * (4 * (b : ℝ)) ^ α * ((digitBox b m D).card : ℝ) *
            ((4 * (b : ℝ)) ^ α * ((digitBox b m D).card : ℝ) ^ (-α)) :=
          hcard_mul.trans (mul_le_mul_of_nonneg_left hNj_neg_bd (by positivity))
    _ = (2 * (b : ℝ)) * (4 * (b : ℝ)) ^ α * (4 * (b : ℝ)) ^ α *
          (((digitBox b m D).card : ℝ) * ((digitBox b m D).card : ℝ) ^ (-α)) := by ring
    _ ≤ (2 * (b : ℝ)) * (4 * (b : ℝ)) * (4 * (b : ℝ)) * ((digitBox b m D).card : ℝ) ^ (1 - α) := by
          rw [hbox_comb]; gcongr
    _ = 32 * (b : ℝ) ^ 3 * ((digitBox b m D).card : ℝ) ^ (1 - α) := by ring

set_option maxHeartbeats 4000000 in
lemma main_theorem (b : ℕ) (hb : 2 ≤ b) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧
      ∀ k : ℕ, ∀ D : ℕ → Finset ℕ, GoodAlphabet b k D →
        let S := digitBox b k D
        ((S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n))).card : ℝ) ≤
          C * (1 + (S.card : ℝ)) ^ (1 - δ) := by
  obtain ⟨θ₁, hθ0, hθ16, hmaj⟩ := major_arcs_dichotomy
  have hb0 : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  have hb2r : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1r : (1 : ℝ) < b := by linarith only [hb2r]
  let ρ : ℝ := 1 - 1 / (4 * (b : ℝ) ^ 7)
  have hρ0 : 0 < ρ := by
    have : 4 ≤ 4 * (b : ℝ) ^ 7 := by
      have : (1 : ℝ) ≤ (b : ℝ) ^ 7 := one_le_pow₀ (by linarith only [hb2r])
      linarith only [this]
    have h1 : 1 / (4 * (b : ℝ) ^ 7) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
    dsimp [ρ]; linarith only [h1]
  have hρ1 : ρ < 1 := by
    have : 0 < 1 / (4 * (b : ℝ) ^ 7) := by positivity
    dsimp [ρ]; linarith only [this]
  have hρ_sq1 : ρ ^ 2 < 1 := by nlinarith only [hρ0, hρ1]
  have h_bθ : 1 < (b : ℝ) ^ (θ₁ / 8) := Real.one_lt_rpow hb1r (by positivity)
  have h_tend_r : Filter.Tendsto (fun r : ℕ => 1 + 2 * (b : ℝ) ^ 2 * (ρ ^ 2) ^ r)
      Filter.atTop (𝓝 1) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hρ_sq1).const_mul (2 * (b : ℝ) ^ 2)
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add h0
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.1 (h_tend_r.eventually_le_const h_bθ)
  let r : ℕ := max r₀ 1
  have hr : 1 ≤ r := le_max_right _ _
  have hr_rho : 1 + 2 * (b : ℝ) ^ 2 * ρ ^ (2 * r) ≤ (b : ℝ) ^ (θ₁ / 8) := by
    have h1 := hr₀ r (le_max_left _ _)
    rwa [← pow_mul] at h1
  let α : ℝ := θ₁ / (16 * (r : ℝ))
  have hα0 : 0 < α := by positivity
  have hα_half : α ≤ 1 / 2 := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hden : 16 ≤ 16 * (r : ℝ) := by linarith only [hr1]
    have hle : θ₁ / (16 * (r : ℝ)) ≤ θ₁ / 16 := div_le_div_of_nonneg_left hθ0.le (by norm_num) hden
    dsimp [α]
    linarith only [hle, hθ16]
  have hα_lt1 : α < 1 := by linarith only [hα_half]
  obtain ⟨N_maj, _, hmaj_N⟩ := hmaj α hα0
  obtain ⟨N_min, _, hmin_N⟩ := minor_arc_sup_bound θ₁ hθ0 hθ16
  have h_log2 : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-α))
      Filter.atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hα0).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.rpow_neg hN0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  obtain ⟨N_log2, hN_log2⟩ := Filter.eventually_atTop.1 (h_log2.eventually_le_const zero_lt_one)
  have hlog2_N : ∀ N : ℕ, N_log2 ≤ N → (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ α := by
    intro N hN
    by_cases hN0 : N = 0
    · subst hN0
      rw [Nat.cast_zero, Real.log_zero, zero_pow two_ne_zero, Real.zero_rpow hα0.ne']
    · have hNr : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
      have hbd := hN_log2 N hN
      have hrp := mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hNr.le α)
      have hinv : (N : ℝ) ^ (-α) * (N : ℝ) ^ α = 1 := by
        rw [← Real.rpow_add hNr, neg_add_cancel, Real.rpow_zero]
      rw [mul_assoc, hinv, mul_one, one_mul] at hrp
      exact hrp
  let N_thresh : ℕ := max (max N_maj N_min) (max N_log2 1000)
  let J : ℕ := Nat.log 2 b + 2
  have h2j_le : ∀ j < J, 2 ^ j ≤ 2 * b := by
    intro j hj
    have hpow_le : 2 ^ (Nat.log 2 b + 1) ≤ 2 * b := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    exact (Nat.pow_le_pow_right (by decide) (by omega : j ≤ Nat.log 2 b + 1)).trans hpow_le
  have h2b_le_J : 2 * b ≤ 2 ^ J := by
    have hb_lt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
    dsimp [J]; rw [pow_succ']; omega
  let β_b : ℝ := Real.log 2 / (2 * Real.log (b : ℝ))
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogb_ge : Real.log (2 : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by norm_num) hb2r
  have hlogb_pos : 0 < Real.log (b : ℝ) := lt_of_lt_of_le hlog2_pos hlogb_ge
  have hβ0 : 0 < β_b := by positivity
  have hβ_half : β_b ≤ 1 / 2 := by
    dsimp [β_b]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hlogb_ge]
  have hb_β_eq : (b : ℝ) ^ β_b = Real.sqrt 2 := by
    rw [Real.rpow_def_of_pos hbr, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    dsimp [β_b]
    field_simp [hlogb_pos.ne']
  let δ : ℝ := min α β_b
  have hδ0 : 0 < δ := lt_min hα0 hβ0
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by linarith only [hβ_half])
  let C : ℝ := 1 + 4 * (b : ℝ) * (N_thresh : ℝ) + 128 * (b : ℝ) ^ 3 * (J : ℝ)
  have hC0 : 0 < C := by positivity
  refine ⟨δ, C, hδ0, hδ1, hC0, ?_⟩
  intro k D hD
  let S := digitBox b k D
  let E_all := S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n))
  have hS_ge1 : (1 : ℝ) ≤ S.card := by
    have := two_pow_le_card_digitBox hb hD
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact_mod_cast hpow.trans this
  have hS_pos : (0 : ℝ) < S.card := zero_lt_one.trans_le hS_ge1
  have h1S : (1 : ℝ) ≤ 1 + (S.card : ℝ) := by linarith only [hS_ge1]
  have h1S_pow_ge1 : (1 : ℝ) ≤ (1 + (S.card : ℝ)) ^ (1 - δ) :=
    Real.one_le_rpow h1S (by linarith only [hδ1])
  have hS_α_le_δ : (S.card : ℝ) ^ (1 - α) ≤ (1 + (S.card : ℝ)) ^ (1 - δ) := by
    have h1 : (S.card : ℝ) ^ (1 - α) ≤ (S.card : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hS_ge1 (by linarith only [min_le_left α β_b])
    have h2 : (S.card : ℝ) ^ (1 - δ) ≤ (1 + (S.card : ℝ)) ^ (1 - δ) :=
      Real.rpow_le_rpow hS_pos.le (by linarith) (by linarith only [hδ1])
    exact h1.trans h2
  -- Split `E_all` into `E_small` (`n < b^(k/2)`), `E_tiny` (`n < 4*b*N_thresh`), and `E_big`:
  let E_small := E_all.filter (fun n => n < b ^ (k / 2))
  let E_tiny := E_all.filter (fun n => n < 4 * b * N_thresh)
  let E_big := E_all.filter (fun n => b ^ (k / 2) ≤ n ∧ 4 * b * N_thresh ≤ n)
  have hsplit_union : E_all ⊆ E_small ∪ (E_tiny ∪ E_big) := by
    intro n hn
    by_cases h1 : n < b ^ (k / 2)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h1⟩)
    · by_cases h2 : n < 4 * b * N_thresh
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hn, le_of_not_gt h1, le_of_not_gt h2⟩))
  have hcard_split : (E_all.card : ℝ) ≤ (E_small.card : ℝ) + (E_tiny.card : ℝ) + (E_big.card : ℝ) := by
    have hc : E_all.card ≤ E_small.card + (E_tiny.card + E_big.card) :=
      (Finset.card_le_card hsplit_union).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    exact_mod_cast (by omega : E_all.card ≤ E_small.card + E_tiny.card + E_big.card)
  -- 1) Bound `E_small`:
  have hE_small_bd : (E_small.card : ℝ) ≤ (1 + (S.card : ℝ)) ^ (1 - δ) := by
    have hsub : E_small ⊆ digitBox b (k / 2) D := fun n hn => by
      have hf := Finset.mem_filter.mp hn
      have hs := (Finset.mem_filter.mp hf.1).1
      exact digitBox_filter_lt_subset (Nat.div_le_self k 2) (Finset.mem_filter.mpr ⟨hs, hf.2⟩)
    have hc_mul : ((digitBox b (k / 2) D).card : ℝ) * (2 : ℝ) ^ (k - k / 2) ≤ (S.card : ℝ) := by
      exact_mod_cast card_digitBox_mul_two_pow_le hb hD (Nat.div_le_self k 2)
    have hS_bk : (S.card : ℝ) ≤ (b : ℝ) ^ k := by exact_mod_cast card_digitBox_le_pow (b := b) (k := k) (D := D)
    have hS_β : (S.card : ℝ) ^ β_b ≤ (2 : ℝ) ^ (k - k / 2) := by
      have h1 : (S.card : ℝ) ^ β_b ≤ ((b : ℝ) ^ k) ^ β_b :=
        Real.rpow_le_rpow hS_pos.le hS_bk hβ0.le
      have h2 : ((b : ℝ) ^ k) ^ β_b = (Real.sqrt 2) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbr.le, mul_comm (k : ℝ), Real.rpow_mul hbr.le,
          Real.rpow_natCast, hb_β_eq]
      have h3 : (Real.sqrt 2) ^ k = (2 : ℝ) ^ ((k : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have h4 : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ (k - k / 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) (k - k / 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by have hk : k ≤ 2 * (k - k / 2) := by omega
              have hkr : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by exact_mod_cast hk
              linarith only [hkr])
      calc
        (S.card : ℝ) ^ β_b ≤ ((b : ℝ) ^ k) ^ β_b := h1
        _ = (Real.sqrt 2) ^ k := h2
        _ = (2 : ℝ) ^ ((k : ℝ) / 2) := h3
        _ ≤ (2 : ℝ) ^ (k - k / 2) := h4
    have hbox_mul : (E_small.card : ℝ) * (S.card : ℝ) ^ β_b ≤ (S.card : ℝ) := by
      have h1 : (E_small.card : ℝ) ≤ (digitBox b (k / 2) D).card := by
        exact_mod_cast Finset.card_le_card hsub
      calc
        (E_small.card : ℝ) * (S.card : ℝ) ^ β_b ≤ ((digitBox b (k / 2) D).card : ℝ) * (2 : ℝ) ^ (k - k / 2) :=
              mul_le_mul h1 hS_β (Real.rpow_nonneg hS_pos.le _) (Nat.cast_nonneg _)
        _ ≤ (S.card : ℝ) := hc_mul
    have hE_S : (E_small.card : ℝ) ≤ (S.card : ℝ) ^ (1 - β_b) := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hS_pos β_b)
      rw [← Real.rpow_add hS_pos, show (1 - β_b) + β_b = 1 by ring, Real.rpow_one]
      exact hbox_mul
    exact hE_S.trans ((Real.rpow_le_rpow_of_exponent_le hS_ge1 (by linarith only [min_le_right α β_b])).trans
      (Real.rpow_le_rpow hS_pos.le (by linarith) (by linarith only [hδ1])))
  -- 2) Bound `E_tiny`:
  have hE_tiny_bd : (E_tiny.card : ℝ) ≤ 4 * (b : ℝ) * (N_thresh : ℝ) * (1 + (S.card : ℝ)) ^ (1 - δ) := by
    have hsub : E_tiny ⊆ Finset.range (4 * b * N_thresh) := fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    have h1 : (E_tiny.card : ℝ) ≤ 4 * (b : ℝ) * (N_thresh : ℝ) := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      exact_mod_cast hc
    calc
      (E_tiny.card : ℝ) ≤ (4 * (b : ℝ) * (N_thresh : ℝ)) * 1 := (mul_one (4 * (b : ℝ) * (N_thresh : ℝ))).symm ▸ h1
      _ ≤ (4 * (b : ℝ) * (N_thresh : ℝ)) * (1 + (S.card : ℝ)) ^ (1 - δ) :=
            mul_le_mul_of_nonneg_left h1S_pow_ge1 (by positivity)
  -- 3) Bound `E_big`:
  let M_big := (Finset.Ioc (k / 2) k).filter (fun m => 4 * b * N_thresh < b ^ m)
  let block (m j : ℕ) : Finset ℕ :=
    (E_all.filter (fun n => n < b ^ m)).filter (fun n => (b ^ m / 2 ^ j) / 2 < n ∧ n ≤ b ^ m / 2 ^ j)
  have hE_big_cover : E_big ⊆ M_big.biUnion (fun m => (Finset.range J).biUnion (block m)) := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hn_all := hnf.1
    have hn_S := (Finset.mem_filter.mp hn_all).1
    have hn_lt : n < b ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hn_S).1
    have hn_lo : b ^ (k / 2) ≤ n := hnf.2.1
    have hn_nt : 4 * b * N_thresh ≤ n := hnf.2.2
    have hex_m : ∃ m ∈ Finset.Ioc (k / 2) k, b ^ (m - 1) ≤ n ∧ n < b ^ m := by
      have hk_gt : k / 2 < k := by
        by_contra! hle
        have hpow : b ^ k ≤ b ^ (k / 2) := Nat.pow_le_pow_right hb0 hle
        omega
      let U := (Finset.Ioc (k / 2) k).filter (fun m => n < b ^ m)
      have hk_U : k ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk_gt, le_rfl⟩, hn_lt⟩
      let m := U.min' ⟨k, hk_U⟩
      have hm_U : m ∈ U := Finset.min'_mem U ⟨k, hk_U⟩
      have hm_Ioc := (Finset.mem_filter.mp hm_U).1
      have hm_lt : n < b ^ m := (Finset.mem_filter.mp hm_U).2
      have hm_gt : k / 2 < m := (Finset.mem_Ioc.mp hm_Ioc).1
      have hm_le : m ≤ k := (Finset.mem_Ioc.mp hm_Ioc).2
      have hm_prev : b ^ (m - 1) ≤ n := by
        by_cases h1 : m - 1 = k / 2
        · rw [h1]; exact hn_lo
        · have hnot : m - 1 ∉ U := fun h => by
            have := Finset.min'_le U (m - 1) h
            omega
          simp only [U, Finset.mem_filter, Finset.mem_Ioc, not_and, not_lt] at hnot
          exact hnot ⟨by omega, by omega⟩
      exact ⟨m, hm_Ioc, hm_prev, hm_lt⟩
    obtain ⟨m, hm_Ioc, hm_prev, hm_lt⟩ := hex_m
    have hm_M : m ∈ M_big := Finset.mem_filter.mpr ⟨hm_Ioc, by omega⟩
    have hm_pos : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm_Ioc).1; omega
    have hbm_div : b ^ m / 2 ^ J < n := by
      have h1 : b ^ m / 2 ^ J < b ^ (m - 1) := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) J)]
        have heq : b ^ m = b ^ (m - 1) * b := by
          cases m with
          | zero => omega
          | succ m' => rw [Nat.succ_sub_one, pow_succ]
        have hpos : 0 < b ^ (m - 1) := pow_pos hb0 (m - 1)
        calc
          b ^ m = b ^ (m - 1) * b := heq
          _ < b ^ (m - 1) * (2 * b) := by nlinarith only [hb, hpos]
          _ ≤ b ^ (m - 1) * 2 ^ J := Nat.mul_le_mul_left _ h2b_le_J
      exact lt_of_lt_of_le h1 hm_prev
    obtain ⟨j, hj_lt, h1, h2⟩ := dyadic_Ioc_cover (b ^ m) J n hbm_div hm_lt.le
    refine Finset.mem_biUnion.mpr ⟨m, hm_M, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hn_all, hm_lt⟩, h1, h2⟩
  have hE_big_bd : (E_big.card : ℝ) ≤ 128 * (b : ℝ) ^ 3 * (J : ℝ) * (1 + (S.card : ℝ)) ^ (1 - δ) := by
    have hcard_union : (E_big.card : ℝ) ≤ ∑ m ∈ M_big, ∑ j ∈ Finset.range J, ((block m j).card : ℝ) := by
      have h1 : E_big.card ≤ ∑ m ∈ M_big, ∑ j ∈ Finset.range J, (block m j).card :=
        (Finset.card_le_card hE_big_cover).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))
      exact_mod_cast h1
    have hblock_le : ∀ m ∈ M_big, ∀ j ∈ Finset.range J,
        ((block m j).card : ℝ) ≤ 32 * (b : ℝ) ^ 3 * ((digitBox b m D).card : ℝ) ^ (1 - α) := by
      intro m hm j hj
      have hm_Ioc := (Finset.mem_filter.mp hm).1
      exact block_exception_bound b k m j r N_thresh N_maj N_min N_log2 θ₁ α hb hr hθ0 hθ16 rfl
        hr_rho hmaj_N hmin_N hlog2_N le_rfl (Finset.mem_Ioc.mp hm_Ioc).2
        (Finset.mem_filter.mp hm).2 (h2j_le j (Finset.mem_range.mp hj)) D hD
    have hbox_decay : ∀ m ∈ M_big,
        ((digitBox b m D).card : ℝ) ^ (1 - α) ≤ (S.card : ℝ) ^ (1 - α) * (3 / 4 : ℝ) ^ (k - m) := by
      intro m hm
      have hm_le : m ≤ k := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
      have hc_mul : ((digitBox b m D).card : ℝ) * (2 : ℝ) ^ (k - m) ≤ (S.card : ℝ) := by
        exact_mod_cast card_digitBox_mul_two_pow_le hb hD hm_le
      have h1 : ((digitBox b m D).card : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (k - m)) ^ (1 - α) ≤
          (S.card : ℝ) ^ (1 - α) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hc_mul (by linarith only [hα_lt1])
      have h2_neg : ((2 : ℝ) ^ (-(1 - α))) ^ (k - m) ≤ (3 / 4 : ℝ) ^ (k - m) := by
        have hstep : (2 : ℝ) ^ (-(1 - α)) ≤ 3 / 4 := by
          have h1 : (2 : ℝ) ^ (-(1 - α)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hα_half])
          have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
            have hinv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 2 := by
              rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
            rw [hinv, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
              nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            nlinarith [Real.sqrt_nonneg 2]
          exact h1.trans h2
        exact pow_le_pow_left₀ (by positivity) hstep (k - m)
      have hpos2 : 0 < ((2 : ℝ) ^ (k - m)) ^ (1 - α) := by positivity
      have hinv2 : ((2 : ℝ) ^ (-(1 - α))) ^ (k - m) * ((2 : ℝ) ^ (k - m)) ^ (1 - α) = 1 := by
        have hswap : ((2 : ℝ) ^ (k - m)) ^ (1 - α) = ((2 : ℝ) ^ (1 - α)) ^ (k - m) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [hswap, ← mul_pow, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_pow]
      calc
        ((digitBox b m D).card : ℝ) ^ (1 - α)
            = ((digitBox b m D).card : ℝ) ^ (1 - α) *
                (((2 : ℝ) ^ (k - m)) ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ (k - m)) := by
              rw [mul_comm (((2 : ℝ) ^ (k - m)) ^ (1 - α)), hinv2, mul_one]
        _ ≤ (S.card : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ (k - m) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (S.card : ℝ) ^ (1 - α) * (3 / 4 : ℝ) ^ (k - m) := by gcongr
    have hgeom : (∑ m ∈ M_big, (3 / 4 : ℝ) ^ (k - m)) ≤ 4 := by
      have hsub_M : M_big ⊆ Finset.Iic k := fun m hm =>
        Finset.mem_Iic.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
      have h1 : (∑ m ∈ M_big, (3 / 4 : ℝ) ^ (k - m)) ≤ ∑ m ∈ Finset.range (k + 1), (3 / 4 : ℝ) ^ (k - m) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.mem_Iic.mp (hsub_M hm)))) (fun _ _ _ => by positivity)
      have hflip : (∑ m ∈ Finset.range (k + 1), (3 / 4 : ℝ) ^ (k - m)) =
          ∑ u ∈ Finset.range (k + 1), (3 / 4 : ℝ) ^ u := by
        apply Finset.sum_bij (fun m _ => k - m)
        · intro m hm; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
        · intro m₁ hm₁ m₂ hm₂ heq; have := Finset.mem_range.mp hm₁; have := Finset.mem_range.mp hm₂; omega
        · intro u hu; exact ⟨k - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega),
            by have := Finset.mem_range.mp hu; omega⟩
        · intro _ _; rfl
      have hgs : (∑ u ∈ Finset.range (k + 1), (3 / 4 : ℝ) ^ u) ≤ 4 := by
        rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
        have h34 : ((3 / 4 : ℝ) ^ (k + 1) - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ (k + 1) := by ring
        have hnn : 0 ≤ (3 / 4 : ℝ) ^ (k + 1) := by positivity
        linarith only [h34, hnn]
      exact h1.trans (hflip ▸ hgs)
    calc
      (E_big.card : ℝ)
          ≤ ∑ m ∈ M_big, ∑ j ∈ Finset.range J, ((block m j).card : ℝ) := hcard_union
      _ ≤ ∑ m ∈ M_big, ∑ _j ∈ Finset.range J, 32 * (b : ℝ) ^ 3 * ((digitBox b m D).card : ℝ) ^ (1 - α) :=
            Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun j hj => hblock_le m hm j hj))
      _ ≤ ∑ m ∈ M_big, (J : ℝ) * (32 * (b : ℝ) ^ 3 * ((S.card : ℝ) ^ (1 - α) * (3 / 4 : ℝ) ^ (k - m))) := by
            apply Finset.sum_le_sum; intro m hm
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbox_decay m hm) (by positivity))
              (Nat.cast_nonneg J)
      _ = 32 * (b : ℝ) ^ 3 * (J : ℝ) * (S.card : ℝ) ^ (1 - α) * ∑ m ∈ M_big, (3 / 4 : ℝ) ^ (k - m) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _; ring
      _ ≤ 32 * (b : ℝ) ^ 3 * (J : ℝ) * (S.card : ℝ) ^ (1 - α) * 4 := by gcongr
      _ = 128 * (b : ℝ) ^ 3 * (J : ℝ) * (S.card : ℝ) ^ (1 - α) := by ring
      _ ≤ 128 * (b : ℝ) ^ 3 * (J : ℝ) * (1 + (S.card : ℝ)) ^ (1 - δ) := by gcongr
  calc
    (E_all.card : ℝ) ≤ (E_small.card : ℝ) + (E_tiny.card : ℝ) + (E_big.card : ℝ) := hcard_split
    _ ≤ (1 + (S.card : ℝ)) ^ (1 - δ) +
          4 * (b : ℝ) * (N_thresh : ℝ) * (1 + (S.card : ℝ)) ^ (1 - δ) +
          128 * (b : ℝ) ^ 3 * (J : ℝ) * (1 + (S.card : ℝ)) ^ (1 - δ) := by linarith only [hE_small_bd, hE_tiny_bd, hE_big_bd]
    _ = C * (1 + (S.card : ℝ)) ^ (1 - δ) := by dsimp [C]; ring

end MainAssembly

end DigitalMovingAlphabets

theorem Conjectures.Goldbach.DigitalMovingAlphabets :
  by
    classical
    exact ∀ b : ℕ, 2≤b → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∀ k : ℕ, ∀ D : ℕ → Finset ℕ, (∀ i < k, D i ⊆ Finset.range b ∧ 2≤(D i).card) → let S := (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ (i)) % b ∈ D i); (((S).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(1+(S.card:ℝ))^(1-δ) := by
  intro b hb
  obtain ⟨δ, C, hδ0, hδ1, hC0, hbound⟩ := DigitalMovingAlphabets.main_theorem b hb
  refine ⟨δ, C, hδ0, hδ1, hC0, ?_⟩
  intro k D hD
  have hmain := hbound k D hD
  dsimp only at hmain ⊢
  have hS : (Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D i) =
      DigitalMovingAlphabets.digitBox b k D := by
    unfold DigitalMovingAlphabets.digitBox
    congr 1
  rw [hS]
  convert hmain using 2

