import Goldbach.DoubleSieveProfileRegular

/-! # Double sieve · A1: distribution functions of sums of uniform variables

`Fk 0 = 1_{[0,∞)}`, `Fk (k+1) y = ∫_0^1 Fk k (y - s) ds` (the distribution function of a sum of `k`
uniform variables on `[0,1]`). Monotone, values in `[0,1]`, `1`-Lipschitz for `k ≥ 1`,
`Fk k y = y^k/k!` on `[0,1]`, symmetric `Fk k (k - y) = 1 - Fk k y` (`k ≥ 1`). Hence the Irwin–Hall
density `IH₅(σ) = Fk 4 σ - Fk 4 (σ-1)` at integers is `dsIH5 σ` (`1/24, 11/24, 11/24, 1/24`). -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

/-- Distribution function of the sum of `k` uniform variables. -/
def Fk : ℕ → ℝ → ℝ
  | 0 => fun v => if 0 ≤ v then 1 else 0
  | k + 1 => fun y => ∫ s in (0 : ℝ)..1, Fk k (y - s)

lemma Fk_zero (v : ℝ) : Fk 0 v = if 0 ≤ v then 1 else 0 := rfl

lemma Fk_succ (k : ℕ) (y : ℝ) : Fk (k + 1) y = ∫ s in (0 : ℝ)..1, Fk k (y - s) := rfl

lemma Fk_props (k : ℕ) : Monotone (Fk k) ∧ ∀ y, 0 ≤ Fk k y ∧ Fk k y ≤ 1 := by
  induction k with
  | zero =>
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · simp only [Fk_zero]
      split_ifs <;> first | (exfalso; linarith) | norm_num
    · simp only [Fk_zero]; split_ifs <;> norm_num
  | succ k ih =>
    obtain ⟨hm, hb⟩ := ih
    have hmeas : Measurable (Fk k) := hm.measurable
    have hii : ∀ y : ℝ, IntervalIntegrable (fun s => Fk k (y - s)) volume 0 1 := fun y =>
      ii_of_bdd (M := 1) (hmeas.comp (measurable_const.sub measurable_id)) (by norm_num)
        fun s _ => by rw [abs_of_nonneg (hb _).1]; exact (hb _).2
    refine ⟨fun a b hab => ?_, fun y => ⟨?_, ?_⟩⟩
    · rw [Fk_succ, Fk_succ]
      exact intervalIntegral.integral_mono_on (by norm_num) (hii a) (hii b)
        fun s _ => hm (by linarith)
    · rw [Fk_succ]
      exact intervalIntegral.integral_nonneg (by norm_num) fun s _ => (hb _).1
    · rw [Fk_succ]
      calc _ ≤ ∫ s in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num) (hii y) intervalIntegrable_const
              fun s _ => (hb _).2
        _ = 1 := by simp

lemma ioc_int_zero {f : ℝ → ℝ} {a b : ℝ} (h : ∀ s ∈ Ioc a b, f s = 0) :
    ∫ s in Ioc a b, f s = 0 := by
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) h]
  simp

lemma Fk_mono (k : ℕ) : Monotone (Fk k) := (Fk_props k).1
lemma Fk_nonneg (k : ℕ) (y : ℝ) : 0 ≤ Fk k y := ((Fk_props k).2 y).1
lemma Fk_le_one (k : ℕ) (y : ℝ) : Fk k y ≤ 1 := ((Fk_props k).2 y).2
lemma measurable_Fk (k : ℕ) : Measurable (Fk k) := (Fk_mono k).measurable

lemma Fk_ii (k : ℕ) (y a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun s => Fk k (y - s)) volume a b :=
  ii_of_bdd (M := 1) ((measurable_Fk k).comp (measurable_const.sub measurable_id)) hab
    fun s _ => by rw [abs_of_nonneg (Fk_nonneg _ _)]; exact Fk_le_one _ _

lemma Fk_ii' (k : ℕ) (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable (Fk k) volume a b :=
  ii_of_bdd (M := 1) (measurable_Fk k) hab
    fun s _ => by rw [abs_of_nonneg (Fk_nonneg _ _)]; exact Fk_le_one _ _

/-- `Fk (k+1) y = ∫_{y-1}^{y} Fk k`. -/
lemma Fk_succ' (k : ℕ) (y : ℝ) : Fk (k + 1) y = ∫ v in y - 1..y, Fk k v := by
  rw [Fk_succ, intervalIntegral.integral_comp_sub_left (Fk k) y, sub_zero]

lemma Fk_neg (k : ℕ) {v : ℝ} (hv : v < 0) : Fk k v = 0 := by
  induction k generalizing v with
  | zero => rw [Fk_zero, if_neg (not_le.mpr hv)]
  | succ k ih =>
    rw [Fk_succ, intervalIntegral.integral_of_le (by norm_num)]
    exact ioc_int_zero fun s hs => ih (by linarith [hs.1])

lemma Fk_nonpos (k : ℕ) (hk : 1 ≤ k) {v : ℝ} (hv : v ≤ 0) : Fk k v = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Fk_succ, intervalIntegral.integral_of_le (by norm_num)]
  exact ioc_int_zero fun s hs => Fk_neg j (by linarith [hs.1])

lemma Fk_one (y : ℝ) : Fk 1 y = max 0 (min y 1) := by
  rcases le_or_gt y 0 with h | h
  · rw [Fk_nonpos 1 le_rfl h, max_eq_left (min_le_of_left_le h)]
  have hone : ∀ a b : ℝ, a ≤ b → (∀ s ∈ Ioc a b, s ≤ y) →
      ∫ s in a..b, Fk 0 (y - s) = b - a := fun a b hab hs => by
    rw [intervalIntegral.integral_of_le hab]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ℝ)) fun s hst => by
      simp only [Fk_zero]; rw [if_pos (by linarith [hs s hst])]]
    simp [hab]
  rcases le_or_gt y 1 with h1 | h1
  · rw [max_eq_right (le_min h.le zero_le_one), min_eq_left h1, Fk_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (b := y) (Fk_ii 0 _ _ _ h.le)
        (Fk_ii 0 _ _ _ h1), hone 0 y h.le fun s hs => hs.2]
    have e1 : ∫ s in y..1, Fk 0 (y - s) = 0 := by
      rw [intervalIntegral.integral_of_le h1]
      exact ioc_int_zero fun s hs => by simp only [Fk_zero]; rw [if_neg (by linarith [hs.1])]
    rw [e1]; ring
  · rw [max_eq_right (le_min h.le zero_le_one), min_eq_right h1.le, Fk_succ,
      hone 0 1 (by norm_num) fun s hs => by linarith [hs.2]]
    ring

lemma Fk_lip (k : ℕ) (hk : 1 ≤ k) (y y' : ℝ) : |Fk k y - Fk k y'| ≤ |y - y'| := by
  induction k generalizing y y' with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      rw [Fk_one, Fk_one]
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero]
      refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
      rw [sub_self, abs_zero]
      exact max_le le_rfl (abs_nonneg _)
    · rw [Fk_succ, Fk_succ, ← intervalIntegral.integral_sub (Fk_ii k y 0 1 (by norm_num))
        (Fk_ii k y' 0 1 (by norm_num))]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (f := fun s => Fk k (y - s) - Fk k (y' - s)) (C := |y - y'|) fun s _ => by
          rw [Real.norm_eq_abs]
          have := ih hpos (y - s) (y' - s)
          rwa [show y - s - (y' - s) = y - y' by ring] at this
      simpa using h

lemma Fk_pow (k : ℕ) (hk : 1 ≤ k) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Fk k y = y ^ k / (k.factorial : ℝ) := by
  induction k generalizing y with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · subst hk0
      rw [Fk_one, min_eq_left h1, max_eq_right h0]; simp
    · rw [Fk_succ', ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        (Fk_ii' k _ _ (by linarith)) (Fk_ii' k _ _ h0)]
      have e1 : ∫ v in y - 1..0, Fk k v = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact ioc_int_zero fun s hs => Fk_nonpos k hpos hs.2
      have e2 : ∫ v in (0 : ℝ)..y, Fk k v = ∫ v in (0 : ℝ)..y, v ^ k / (k.factorial : ℝ) := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [uIcc_of_le h0] at hv
        exact ih hpos hv.1 (hv.2.trans h1)
      rw [e1, e2, zero_add, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      field_simp
      ring

lemma Fk_symm (k : ℕ) (hk : 1 ≤ k) (y : ℝ) : Fk k (k - y) = 1 - Fk k y := by
  induction k generalizing y with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · subst hk0
      push_cast
      simp only [Fk_one]
      rcases le_or_gt y 0 with h | h
      · have e1 : max 0 (min (1 - y) 1) = (1 : ℝ) := by
          rw [min_eq_right (by linarith)]; norm_num
        have e2 : max 0 (min y 1) = (0 : ℝ) := max_eq_left (min_le_of_left_le h)
        rw [e1, e2]; ring
      rcases le_or_gt y 1 with h1 | h1
      · have e1 : max 0 (min (1 - y) 1) = 1 - y := by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        have e2 : max 0 (min y 1) = y := by rw [min_eq_left h1, max_eq_right h.le]
        rw [e1, e2]
      · have e1 : max 0 (min (1 - y) 1) = (0 : ℝ) := by
          rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        have e2 : max 0 (min y 1) = (1 : ℝ) := by rw [min_eq_right h1.le]; norm_num
        rw [e1, e2]; ring
    · rw [Fk_succ, Fk_succ]
      have e : ∀ s : ℝ, Fk k (((k + 1 : ℕ) : ℝ) - y - s) = 1 - Fk k (y - (1 - s)) := fun s => by
        rw [← ih hpos]; congr 1; push_cast; ring
      simp only [e]
      have hii : IntervalIntegrable (fun s => Fk k (y - (1 - s))) volume 0 1 :=
        ii_of_bdd (M := 1) ((measurable_Fk k).comp (measurable_const.sub
          (measurable_const.sub measurable_id))) (by norm_num)
          fun s _ => by rw [abs_of_nonneg (Fk_nonneg _ _)]; exact Fk_le_one _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const hii,
        intervalIntegral.integral_comp_sub_left (fun s => Fk k (y - s)) 1]
      simp

/-- The Irwin–Hall density at the integers. -/
lemma IH_values : Fk 4 1 - Fk 4 0 = 1 / 24 ∧ Fk 4 2 - Fk 4 1 = 11 / 24 ∧
    Fk 4 3 - Fk 4 2 = 11 / 24 ∧ Fk 4 4 - Fk 4 3 = 1 / 24 := by
  have h0 : Fk 4 0 = 0 := Fk_nonpos 4 (by norm_num) le_rfl
  have h1 : Fk 4 1 = 1 / 24 := by
    rw [Fk_pow 4 (by norm_num) (by norm_num) le_rfl]; norm_num [Nat.factorial]
  have h2 : Fk 4 2 = 1 / 2 := by
    have := Fk_symm 4 (by norm_num) 2
    norm_num at this
    linarith
  have h3 : Fk 4 3 = 23 / 24 := by
    have := Fk_symm 4 (by norm_num) 1
    norm_num at this
    rw [this, h1]; norm_num
  have h4 : Fk 4 4 = 1 := by
    have := Fk_symm 4 (by norm_num) 0
    norm_num at this
    rw [this, h0]; norm_num
  rw [h0, h1, h2, h3, h4]
  norm_num

/-- Near an integer `σ ∈ {1,2,3,4}`: `Fk 4 u - Fk 4 (u-1) ≤ dsIH5 σ + 2 |u - σ|`. -/
lemma IH_near {σ : ℕ} (h1 : 1 ≤ σ) (h4 : σ ≤ 4) (u : ℝ) :
    Fk 4 u - Fk 4 (u - 1) ≤ dsIH5 σ + 2 * |u - σ| := by
  have l1 := Fk_lip 4 (by norm_num) u σ
  have l2 := Fk_lip 4 (by norm_num) (u - 1) ((σ : ℝ) - 1)
  rw [show u - 1 - ((σ : ℝ) - 1) = u - σ by ring] at l2
  have hv : Fk 4 σ - Fk 4 ((σ : ℝ) - 1) = dsIH5 σ := by
    obtain ⟨a, b, c, d⟩ := IH_values
    interval_cases σ <;> norm_num [dsIH5] <;> linarith
  have := abs_le.mp l1
  have := abs_le.mp l2
  linarith

end DsA1

end

end Goldbach
