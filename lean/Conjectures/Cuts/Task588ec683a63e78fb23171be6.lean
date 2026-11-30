import Mathlib

open scoped BigOperators
open MeasureTheory

/-!
# Proof of `Conjectures.Cuts.Task588ec683a63e78fb23171be6`

Wheel refinement discrepancy bound over dyadic centered cosine integrals on the
resonant minor-arc set `B(n)`. Completely self-contained over Mathlib.
-/

namespace Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux
noncomputable section

/-! ### Core definitions matching the target statement -/

def Q (n : ℕ) : ℕ := Nat.log 2 (n + 2) ^ 2

def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}

def L (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def packet (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)

def K (n : ℕ) (t : ℝ) : ℝ := packet (L n) t / (L n : ℝ)

def B (n : ℕ) : Set ℝ := {t : ℝ | t ∉ arcs n ∧ (1 / 2 : ℝ) < K n t}

def Aset (n : ℕ) : Set ℝ := {t : ℝ | (1 / 2 : ℝ) < K n t}

def V (n h : ℕ) : ℝ :=
  intervalIntegral ((B n).indicator fun t => Real.cos (2 * Real.pi * (h : ℝ) * t))
    0 1 MeasureTheory.volume

def W (h : ℕ) : ℝ :=
  if 2 ∣ h then ((15 / 32 : ℝ) * if 3 ∣ h then 2 else 1) * if 5 ∣ h then 4 else 3 else 0

def R (n : ℕ) : Finset ℕ :=
  (Finset.Icc (max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ) / 16)⌋₊) n.sqrt.sqrt).filter Even

def avgV (n h : ℕ) : ℝ :=
  let J := (R n).filter (fun k => Nat.log 2 k = Nat.log 2 h)
  (∑ k ∈ J, V n k) / (J.card : ℝ)

def primes7 (m : ℕ) : Finset ℕ := (Finset.Icc 7 m).filter Nat.Prime

def localFactor (p h : ℕ) : ℝ :=
  ((p : ℝ) * ((p : ℝ) - (if p ∣ h then (1 : ℝ) else 2))) / ((p : ℝ) - 1) ^ 2

def M (n h : ℕ) : ℝ := W h * ∏ p ∈ primes7 (L n), localFactor p h

def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-! ### Section 1: Measurability, periodicity, and exponential moment -/

lemma measurable_arcs (n : ℕ) : MeasurableSet (arcs n) := by
  let Index := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ Q n ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1}
  have hcover : arcs n = ⋃ i : Index,
      {t : ℝ | |t - (i.val.2 : ℝ) / (i.val.1 : ℝ)| ≤ (Q n : ℝ) / ((i.val.1 : ℝ) * (n : ℝ))} := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hQ, ha, hc, ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q, a), hq, hQ, ha, hc⟩, ht⟩
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1, i.property.2.2.1, i.property.2.2.2, hi⟩
  rw [hcover]
  exact MeasurableSet.iUnion fun _ =>
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet

lemma continuous_packet (m : ℕ) : Continuous (packet m) := by
  unfold packet
  fun_prop

lemma continuous_K (n : ℕ) : Continuous (K n) := by
  unfold K
  exact (continuous_packet (L n)).div_const _

lemma measurable_Aset (n : ℕ) : MeasurableSet (Aset n) :=
  (isOpen_lt continuous_const (continuous_K n)).measurableSet

lemma measurable_B (n : ℕ) : MeasurableSet (B n) :=
  (measurable_arcs n).compl.inter (measurable_Aset n)

lemma intervalIntegrable_indicator_of_continuous {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf : Continuous f) (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator f) MeasureTheory.volume a b :=
  ⟨(hf.intervalIntegrable a b).1.indicator hs, (hf.intervalIntegrable a b).2.indicator hs⟩

lemma intervalIntegrable_indicator_one {s : Set ℝ} {a b : ℝ} (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator (fun _ => (1 : ℝ))) MeasureTheory.volume a b :=
  intervalIntegrable_indicator_of_continuous continuous_const hs

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume a b)
  | @insert x s hx ih =>
    have heq : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [heq]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma periodic_packet (m : ℕ) : Function.Periodic (packet m) 1 := by
  intro t
  unfold packet
  apply Finset.sum_congr rfl
  intro j _
  have heq : 2 * Real.pi * (2 : ℝ) ^ (j + 1) * (t + 1) =
      2 * Real.pi * (2 : ℝ) ^ (j + 1) * t + ((2 ^ (j + 1) : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [heq, Real.cos_add_nat_mul_two_pi]

lemma packet_split (m k : ℕ) (t : ℝ) :
    packet (m + k) t = packet m t + packet k ((2 : ℝ) ^ m * t) := by
  unfold packet
  rw [Finset.sum_range_add]
  apply congrArg (fun u : ℝ => (∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) + u)
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg Real.cos
  rw [show m + j + 1 = m + (j + 1) by omega, pow_add]
  ring

private lemma pairHalves (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..(1 / 2), (f t + f (t + 1 / 2)) := by
  have hs : Continuous (fun t : ℝ => f (t + 1 / 2)) := hf.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hs.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right]
  norm_num only [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)).symm

private lemma scaleHalf (g : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..(1 / 2), g (2 * t)) = (1 / 2) * ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

private lemma doublePeriod (g : ℝ → ℝ) (hc : Continuous g) (hp : Function.Periodic g 1) :
    (∫ t in (0 : ℝ)..1, g (2 * t)) = ∫ t in (0 : ℝ)..1, g t := by
  have hd : Continuous (fun t : ℝ => g (2 * t)) := hc.comp (continuous_const.mul continuous_id)
  rw [pairHalves _ hd]
  simp only [show ∀ t : ℝ, 2 * (t + 1 / 2) = 2 * t + 1 by intro t; ring,
    show ∀ y : ℝ, g (y + 1) = g y from hp]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable ..) (hd.intervalIntegrable ..),
    scaleHalf]
  ring

private lemma doublingTilt (s : ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (hp : Function.Periodic g 1) (hn : ∀ t, 0 ≤ g t) :
    (∫ t in (0 : ℝ)..1, Real.exp (s * Real.cos (2 * Real.pi * t)) * g (2 * t)) ≤
      Real.cosh s * ∫ t in (0 : ℝ)..1, g t := by
  let f := fun t : ℝ => Real.exp (s * Real.cos (2 * Real.pi * t)) * g (2 * t)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hs : Continuous (fun t : ℝ => f (t + 1 / 2)) := hf.comp (continuous_id.add continuous_const)
  have hd : Continuous (fun t : ℝ => (2 * Real.cosh s) * g (2 * t)) := by fun_prop
  change (∫ t in (0 : ℝ)..1, f t) ≤ _
  rw [pairHalves f hf]
  calc
    _ ≤ ∫ t in (0 : ℝ)..(1 / 2), (2 * Real.cosh s) * g (2 * t) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hf.add hs).intervalIntegrable ..)
        (hd.intervalIntegrable ..)
      intro t _
      have hcos : Real.cosh (s * Real.cos (2 * Real.pi * t)) ≤ Real.cosh s := by
        apply Real.cosh_le_cosh.mpr
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_le.mpr
          ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (abs_nonneg s)).trans_eq (mul_one _)
      change Real.exp (s * Real.cos (2 * Real.pi * t)) * g (2 * t) +
        Real.exp (s * Real.cos (2 * Real.pi * (t + 1 / 2))) * g (2 * (t + 1 / 2)) ≤ _
      rw [show 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi by ring, Real.cos_add_pi,
        show 2 * (t + 1 / 2) = 2 * t + 1 by ring, hp (2 * t), mul_neg, ← add_mul]
      rw [Real.cosh_eq] at hcos
      exact mul_le_mul_of_nonneg_right (by linarith) (hn _)
    _ = _ := by rw [intervalIntegral.integral_const_mul, scaleHalf]; ring

private def series (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * (2 : ℝ) ^ j * t)

private lemma periodSeries (m : ℕ) : Function.Periodic (series m) 1 := by
  intro t
  unfold series
  apply Finset.sum_congr rfl
  intro j _
  have heq : 2 * Real.pi * (2 : ℝ) ^ j * (t + 1) =
      2 * Real.pi * (2 : ℝ) ^ j * t + ((2 ^ j : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [heq, Real.cos_add_nat_mul_two_pi]

private lemma seriesSucc (m : ℕ) (t : ℝ) :
    series (m + 1) t = Real.cos (2 * Real.pi * t) + series m (2 * t) := by
  unfold series
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  rw [add_comm (∑ j ∈ Finset.range m, _) _]
  apply congrArg (fun u : ℝ => Real.cos (2 * Real.pi * t) + u)
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [pow_succ]
  ring

lemma exponentialMoment (m : ℕ) (s : ℝ) :
    (∫ t in (0 : ℝ)..1, Real.exp (s * packet m t)) ≤ (Real.cosh s) ^ m := by
  have hc (k : ℕ) : Continuous (fun t => Real.exp (s * series k t)) := by unfold series; fun_prop
  have hp (k : ℕ) : Function.Periodic (fun t => Real.exp (s * series k t)) 1 :=
    fun t => congrArg (fun u : ℝ => Real.exp (s * u)) (periodSeries k t)
  have h (k : ℕ) : (∫ t in (0 : ℝ)..1, Real.exp (s * series k t)) ≤ (Real.cosh s) ^ k := by
    induction k with
    | zero => simp [series]
    | succ k ih =>
      simp only [seriesSucc, mul_add, Real.exp_add]
      exact (doublingTilt s _ (hc k) (hp k) (fun t => (Real.exp_pos _).le)).trans
        ((mul_le_mul_of_nonneg_left ih (Real.cosh_pos _).le).trans_eq (pow_succ' ..).symm)
  have hshift (t : ℝ) : packet m t = series m (2 * t) := by
    unfold packet series
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [pow_succ]
    ring
  simp only [hshift]
  exact (doublePeriod _ (hc m) (hp m)).le.trans (h m)

lemma periodic_integral_len2 (g : ℝ → ℝ) (hg : Continuous g)
    (hp : Function.Periodic g 1) (c : ℝ) :
    (∫ w in (c - 1)..(c + 1), g w) = 2 * ∫ w in (0 : ℝ)..1, g w := by
  have h1 : (∫ w in (c - 1)..(c + 1), g w) =
      (∫ w in (c - 1)..c, g w) + ∫ w in c..(c + 1), g w :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable ..) (hg.intervalIntegrable ..)).symm
  have h2 : (∫ w in (c - 1)..c, g w) = ∫ w in (0 : ℝ)..1, g w := by
    have ha : c - 1 + 1 = c := by ring
    have hb := hp.intervalIntegral_add_eq (c - 1) 0
    simpa only [ha, zero_add] using hb
  have h3 : (∫ w in c..(c + 1), g w) = ∫ w in (0 : ℝ)..1, g w := by
    have hb := hp.intervalIntegral_add_eq c 0
    simpa only [zero_add] using hb
  linarith

lemma periodic_integral_nat (g : ℝ → ℝ) (hg : Continuous g)
    (hp : Function.Periodic g 1) (r : ℕ) :
    (∫ u in (0 : ℝ)..(r : ℝ), g u) = (r : ℝ) * ∫ u in (0 : ℝ)..1, g u := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : (∫ u in (0 : ℝ)..((r + 1 : ℕ) : ℝ), g u) =
        (∫ u in (0 : ℝ)..(r : ℝ), g u) + ∫ u in (r : ℝ)..((r : ℝ) + 1), g u := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable ..) (hg.intervalIntegrable ..)).symm
    have hstep : (∫ u in (r : ℝ)..((r : ℝ) + 1), g u) = ∫ u in (0 : ℝ)..1, g u := by
      simpa only [zero_add] using hp.intervalIntegral_add_eq (r : ℝ) 0
    rw [hsplit, ih, hstep, Nat.cast_add, Nat.cast_one]
    ring

lemma area_B_le (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (B n).indicator (fun _ => (1 : ℝ)) t) ≤ Real.exp (-(L n : ℝ) / 8) := by
  have hm : 0 < L n := by unfold L; omega
  have hmr : (0 : ℝ) < (L n : ℝ) := by exact_mod_cast hm
  have hiB := intervalIntegrable_indicator_one (measurable_B n) (a := (0 : ℝ)) (b := 1)
  have he : Continuous (fun t : ℝ =>
      Real.exp (-(L n : ℝ) / 4) * Real.exp ((1 / 2) * packet (L n) t)) := by
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_packet (L n))))
  calc
    (∫ t in (0 : ℝ)..1, (B n).indicator (fun _ => (1 : ℝ)) t) ≤
        ∫ t in (0 : ℝ)..1, Real.exp (-(L n : ℝ) / 4) * Real.exp ((1 / 2) * packet (L n) t) := by
      apply intervalIntegral.integral_mono_on zero_le_one hiB (he.intervalIntegrable ..)
      intro t _
      rw [← Real.exp_add]
      by_cases ht : t ∈ B n
      · rw [Set.indicator_of_mem ht]
        have hK : (1 / 2 : ℝ) < packet (L n) t / (L n : ℝ) := ht.2
        have hP : (L n : ℝ) / 2 < packet (L n) t := by
          have := (lt_div_iff₀ hmr).mp hK
          linarith
        exact Real.one_le_exp_iff.mpr (by linarith)
      · rw [Set.indicator_of_notMem ht]
        exact (Real.exp_pos _).le
    _ ≤ Real.exp (-(L n : ℝ) / 4) * (Real.cosh (1 / 2)) ^ (L n) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (exponentialMoment (L n) (1 / 2)) (Real.exp_pos _).le
    _ ≤ Real.exp (-(L n : ℝ) / 4) * (Real.exp (1 / 8)) ^ (L n) := by
      have hs := Real.cosh_le_exp_half_sq (1 / 2)
      norm_num at hs
      gcongr
    _ = Real.exp (-(L n : ℝ) / 8) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

lemma abs_V_le_one (n h : ℕ) : |V n h| ≤ 1 := by
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(B n).indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t‖ ≤ 1 := by
    intro t _
    by_cases ht : t ∈ B n
    · rw [Set.indicator_of_mem ht, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    · rw [Set.indicator_of_notMem ht, norm_zero]
      norm_num
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa only [V, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hh

lemma abs_avgV_le_one (n h : ℕ) (hh : h ∈ R n) : |avgV n h| ≤ 1 := by
  let J := (R n).filter (fun k => Nat.log 2 k = Nat.log 2 h)
  have hne : J.Nonempty := ⟨h, Finset.mem_filter.mpr ⟨hh, rfl⟩⟩
  have hcard : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  change |(∑ k ∈ J, V n k) / (J.card : ℝ)| ≤ 1
  rw [abs_div, abs_of_pos hcard, div_le_one hcard]
  calc
    |∑ k ∈ J, V n k| ≤ ∑ k ∈ J, |V n k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ J, (1 : ℝ) := Finset.sum_le_sum (fun k _ => abs_V_le_one n k)
    _ = (J.card : ℝ) := by simp

/-! ### Section 2: Elementary telescoping product and h-truncation bound -/

lemma tel (y : ℕ) (hy : 1 ≤ y) :
    ∏ k ∈ Finset.Icc 2 y, ((k : ℝ) / ((k : ℝ) - 1)) = (y : ℝ) := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases h0 : y = 0
    · subst h0; simp
    · have hy1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr h0
      rw [Finset.prod_Icc_succ_top (by omega), ih hy1]
      have hcast : ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; ring
      rw [hcast, show (y : ℝ) + 1 - 1 = (y : ℝ) by ring, mul_div_assoc']
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h0)

lemma localFactor_nonneg (p h : ℕ) (hp : 7 ≤ p) : 0 ≤ localFactor p h := by
  have h7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  unfold localFactor
  apply div_nonneg _ (sq_nonneg _)
  apply mul_nonneg (by linarith)
  split_ifs <;> linarith

lemma localFactor_le (p h : ℕ) (hp : 7 ≤ p) :
    localFactor p h ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have h7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold localFactor
  have hnum : (p : ℝ) * ((p : ℝ) - if p ∣ h then (1 : ℝ) else 2) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    split_ifs <;> linarith
  calc
    _ ≤ (p : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp

lemma prod_localFactor_nonneg (m h : ℕ) :
    0 ≤ ∏ p ∈ primes7 m, localFactor p h := by
  apply Finset.prod_nonneg
  intro p hp
  exact localFactor_nonneg p h (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1

lemma prod_localFactor_le (m h : ℕ) (hm : 1 ≤ m) :
    (∏ p ∈ primes7 m, localFactor p h) ≤ (m : ℝ) := by
  have h1 : (∏ p ∈ primes7 m, localFactor p h) ≤
      ∏ p ∈ primes7 m, (p : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · exact localFactor_nonneg p h (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    · exact localFactor_le p h (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have h2 : (∏ p ∈ primes7 m, (p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ k ∈ Finset.Icc 2 m, (k : ℝ) / ((k : ℝ) - 1) := by
    have hsub : primes7 m ⊆ Finset.Icc 2 m := by
      intro p hp
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, hpI.2⟩
    refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun k hk => ?_) (fun k hk _ => ?_)
    · have h2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hsub hk)).1
      exact div_nonneg (by linarith) (by linarith)
    · have h2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact (le_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) - 1)).mpr (by linarith)
  exact h1.trans (h2.trans (le_of_eq (tel m hm)))

lemma abs_W_le (h : ℕ) : |W h| ≤ (15 / 4 : ℝ) := by
  unfold W
  split_ifs <;> norm_num

lemma abs_M_sub_W_le (n h : ℕ) : |M n h - W h| ≤ (15 / 4 : ℝ) * (L n : ℝ) := by
  have hL1 : 1 ≤ L n := le_max_left _ _
  have hL1r : (1 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast hL1
  have hP0 := prod_localFactor_nonneg (L n) h
  have hP1 := prod_localFactor_le (L n) h hL1
  have hPsub : |(∏ p ∈ primes7 (L n), localFactor p h) - 1| ≤ (L n : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have heq : M n h - W h = W h * ((∏ p ∈ primes7 (L n), localFactor p h) - 1) := by
    unfold M; ring
  rw [heq, abs_mul]
  exact mul_le_mul (abs_W_le h) hPsub (abs_nonneg _) (by norm_num)

lemma h_truncation_bound (n : ℕ) :
    |2 * ∑ h ∈ R n, (h : ℝ) * (M n h - W h) * (V n h - avgV n h)| ≤
      15 * (L n : ℝ) * ((n.sqrt.sqrt : ℕ) : ℝ) ^ 2 := by
  have hRsub : R n ⊆ Finset.Icc 1 n.sqrt.sqrt := by
    intro h hh
    have hhI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
    have hlow : 1 ≤ max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ) / 16)⌋₊ :=
      (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left _ _)
    exact Finset.mem_Icc.mpr ⟨hlow.trans hhI.1, hhI.2⟩
  have hsumh : (∑ h ∈ R n, (h : ℝ)) ≤ ((n.sqrt.sqrt : ℕ) : ℝ) ^ 2 := by
    calc
      (∑ h ∈ R n, (h : ℝ)) ≤ ∑ _h ∈ R n, ((n.sqrt.sqrt : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro h hh
        exact_mod_cast (Finset.mem_Icc.mp (hRsub hh)).2
      _ = ((R n).card : ℝ) * ((n.sqrt.sqrt : ℕ) : ℝ) := by simp
      _ ≤ ((n.sqrt.sqrt : ℕ) : ℝ) * ((n.sqrt.sqrt : ℕ) : ℝ) := by
        have hcard : (R n).card ≤ n.sqrt.sqrt := by
          calc
            (R n).card ≤ (Finset.Icc 1 n.sqrt.sqrt).card := Finset.card_le_card hRsub
            _ = n.sqrt.sqrt := by simp
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
      _ = ((n.sqrt.sqrt : ℕ) : ℝ) ^ 2 := by ring
  have hterm : ∀ h ∈ R n,
      |(h : ℝ) * (M n h - W h) * (V n h - avgV n h)| ≤
        (h : ℝ) * ((15 / 4 : ℝ) * (L n : ℝ)) * 2 := by
    intro h hh
    have hV : |V n h - avgV n h| ≤ 2 := by
      have h1 := abs_le.mp (abs_V_le_one n h)
      have h2 := abs_le.mp (abs_avgV_le_one n h hh)
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_M_sub_W_le n h) (Nat.cast_nonneg h))
      hV (abs_nonneg _) (by positivity)
  calc
    |2 * ∑ h ∈ R n, (h : ℝ) * (M n h - W h) * (V n h - avgV n h)|
        ≤ 2 * ∑ h ∈ R n, |(h : ℝ) * (M n h - W h) * (V n h - avgV n h)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ h ∈ R n, (h : ℝ) * ((15 / 4 : ℝ) * (L n : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = 15 * (L n : ℝ) * ∑ h ∈ R n, (h : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h _
          ring
    _ ≤ 15 * (L n : ℝ) * ((n.sqrt.sqrt : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsumh (by positivity)

/-! ### Section 3: Algebraic expansion of the refined wheel correction -/

def alpha (p : ℕ) : ℝ := ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2

def An (n : ℕ) : ℝ := ∏ p ∈ primes7 (L n), alpha p

def coeffS (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)

def prodS (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

def T (n d : ℕ) : ℝ := ∑ h ∈ (R n).filter (fun h => d ∣ h), (V n h - avgV n h)

lemma alpha_bounds (p : ℕ) (hp : 7 ≤ p) : 0 ≤ alpha p ∧ alpha p ≤ 1 := by
  have h7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  unfold alpha
  constructor
  · apply div_nonneg <;> nlinarith
  · rw [div_le_one (by nlinarith)]
    nlinarith

lemma An_bounds (n : ℕ) : 0 ≤ An n ∧ An n ≤ 1 := by
  unfold An
  constructor
  · exact Finset.prod_nonneg fun p hp =>
      (alpha_bounds p (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1).1
  · calc
      (∏ p ∈ primes7 (L n), alpha p) ≤ ∏ _p ∈ primes7 (L n), (1 : ℝ) :=
        Finset.prod_le_prod₀
          (fun p hp => (alpha_bounds p (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1).1)
          (fun p hp => (alpha_bounds p (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1).2)
      _ = 1 := Finset.prod_const_one

lemma coeffS_nonneg (m : ℕ) (S : Finset ℕ) (hS : S ⊆ primes7 m) : 0 ≤ coeffS S := by
  unfold coeffS
  apply Finset.prod_nonneg
  intro p hp
  have hp7 : (7 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS hp)).1).1
  exact div_nonneg zero_le_one (by linarith)

lemma localFactor_eq_alpha (p h : ℕ) (hp : 7 ≤ p) :
    localFactor p h = alpha p * (1 + if p ∣ h then (1 : ℝ) / ((p : ℝ) - 2) else 0) := by
  have h7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
  unfold localFactor alpha
  by_cases hd : p ∣ h
  · simp only [hd, ite_true]
    field_simp
    ring
  · simp only [hd, ite_false]
    ring

lemma prodS_dvd_iff (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (h : ℕ) :
    (∀ p ∈ S, p ∣ h) ↔ prodS S ∣ h := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [prodS]
  | @insert a S ha ih =>
    have haP : Nat.Prime a := hS a (Finset.mem_insert_self a S)
    have hSP : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (prodS S) := by
      unfold prodS
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      have hne : a ≠ p := fun heq => ha (heq ▸ hp)
      exact (Nat.coprime_primes haP (hSP p hp)).mpr hne
    rw [prodS, Finset.prod_insert ha]
    change (∀ p ∈ insert a S, p ∣ h) ↔ a * prodS S ∣ h
    constructor
    · intro hall
      have haD : a ∣ h := hall a (Finset.mem_insert_self a S)
      have hSD : prodS S ∣ h := (ih hSP).mp (fun p hp => hall p (Finset.mem_insert_of_mem hp))
      exact hcop.mul_dvd_of_dvd_of_dvd haD hSD
    · intro hmul p hp
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact dvd_trans (dvd_mul_right p (prodS S)) hmul
      · exact (ih hSP).mpr (dvd_trans (dvd_mul_left (prodS S) a) hmul) p hpS

lemma prod_localFactor_expand (n h : ℕ) :
    (∏ p ∈ primes7 (L n), localFactor p h) =
      An n * ∑ S ∈ (primes7 (L n)).powerset, if prodS S ∣ h then coeffS S else 0 := by
  classical
  have h1 : (∏ p ∈ primes7 (L n), localFactor p h) =
      ∏ p ∈ primes7 (L n),
        (alpha p * (1 + if p ∣ h then (1 : ℝ) / ((p : ℝ) - 2) else 0)) := by
    apply Finset.prod_congr rfl
    intro p hp
    exact localFactor_eq_alpha p h (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  rw [h1, Finset.prod_mul_distrib, ← An, Finset.prod_one_add]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have hSsub : S ⊆ primes7 (L n) := Finset.mem_powerset.mp hS
  have hSP : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hSsub hp)).2
  by_cases hd : prodS S ∣ h
  · rw [if_pos hd]
    have hall : ∀ p ∈ S, p ∣ h := (prodS_dvd_iff S hSP h).mpr hd
    unfold coeffS
    apply Finset.prod_congr rfl
    intro p hp
    rw [if_pos (hall p hp)]
  · rw [if_neg hd]
    have hnot : ¬ ∀ p ∈ S, p ∣ h := fun hall => hd ((prodS_dvd_iff S hSP h).mp hall)
    push_neg at hnot
    obtain ⟨p, hpS, hpnd⟩ := hnot
    exact Finset.prod_eq_zero hpS (if_neg hpnd)

lemma W_expand (h : ℕ) (he : 2 ∣ h) :
    W h = (45 / 32 : ℝ) * (if 1 ∣ h then (1 : ℝ) else 0) +
      (45 / 32 : ℝ) * (if 3 ∣ h then (1 : ℝ) else 0) +
      (15 / 32 : ℝ) * (if 5 ∣ h then (1 : ℝ) else 0) +
      (15 / 32 : ℝ) * (if 15 ∣ h then (1 : ℝ) else 0) := by
  have h15 : 15 ∣ h ↔ 3 ∣ h ∧ 5 ∣ h := by
    constructor
    · intro hd
      exact ⟨dvd_trans (by decide : 3 ∣ 15) hd, dvd_trans (by decide : 5 ∣ 15) hd⟩
    · rintro ⟨h3, h5⟩
      exact (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
  unfold W
  rw [if_pos he]
  by_cases h3 : 3 ∣ h <;> by_cases h5 : 5 ∣ h <;> simp [h15, h3, h5] <;> ring

def d0Set : Finset ℕ := {1, 3, 5, 15}

def w0 (d0 : ℕ) : ℝ :=
  if d0 = 1 then 45 / 32 else if d0 = 3 then 45 / 32 else if d0 = 5 then 15 / 32 else 15 / 32

lemma w0_bounds (d0 : ℕ) : 0 ≤ w0 d0 ∧ w0 d0 ≤ 2 := by
  unfold w0
  split_ifs <;> norm_num

lemma W_eq_sum_d0 (h : ℕ) (he : 2 ∣ h) :
    W h = ∑ d0 ∈ d0Set, w0 d0 * (if (2 * d0) ∣ h then (1 : ℝ) else 0) := by
  have hdvd (d0 : ℕ) (hd0 : d0 ∈ d0Set) : (2 * d0) ∣ h ↔ d0 ∣ h := by
    have hcop : Nat.Coprime 2 d0 := by
      fin_cases hd0 <;> decide
    constructor
    · intro hd; exact dvd_trans (dvd_mul_left d0 2) hd
    · intro hd; exact hcop.mul_dvd_of_dvd_of_dvd he hd
  have hsum : (∑ d0 ∈ d0Set, w0 d0 * (if (2 * d0) ∣ h then (1 : ℝ) else 0)) =
      ∑ d0 ∈ d0Set, w0 d0 * (if d0 ∣ h then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro d0 hd0
    simp only [hdvd d0 hd0]
  rw [hsum, W_expand h he]
  simp only [d0Set, w0, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton]
  norm_num
  ring

lemma coprime_two_d0_prodS (m d0 : ℕ) (hd0 : d0 ∈ d0Set) (S : Finset ℕ) (hS : S ⊆ primes7 m) :
    Nat.Coprime (2 * d0) (prodS S) := by
  unfold prodS
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  have hpM := Finset.mem_filter.mp (hS hp)
  have hpP : Nat.Prime p := hpM.2
  have hp7 : 7 ≤ p := (Finset.mem_Icc.mp hpM.1).1
  have hndvd : ¬ p ∣ (2 * d0) := by
    intro hdv
    have hle : p ≤ 2 * d0 := Nat.le_of_dvd (by fin_cases hd0 <;> omega) hdv
    fin_cases hd0
    · omega
    · omega
    · have : p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · norm_num at hdv
      · norm_num at hpP
      · norm_num at hpP
      · norm_num at hpP
    · have hcase : p ∈ Finset.Icc 7 30 := Finset.mem_Icc.mpr ⟨hp7, hle⟩
      have h30 : p ∣ 30 := hdv
      have : p ∣ 2 ∨ p ∣ 3 ∨ p ∣ 5 := by
        rcases hpP.dvd_mul.mp (show p ∣ 6 * 5 from h30) with h6 | h5
        · rcases hpP.dvd_mul.mp (show p ∣ 2 * 3 from h6) with h2 | h3
          · exact Or.inl h2
          · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h5)
      rcases this with h2 | h3 | h5
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) h3; omega
      · have := Nat.le_of_dvd (by decide) h5; omega
  exact (hpP.coprime_iff_not_dvd.mpr hndvd).symm

lemma odd_prodS (m : ℕ) (S : Finset ℕ) (hS : S ⊆ primes7 m) : Odd (prodS S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [prodS]
  | @insert a S ha ih =>
    rw [prodS, Finset.prod_insert ha]
    have haM := Finset.mem_filter.mp (hS (Finset.mem_insert_self a S))
    have haP : Nat.Prime a := haM.2
    have ha7 : 7 ≤ a := (Finset.mem_Icc.mp haM.1).1
    have haOdd : Odd a := haP.odd_of_ne_two (by omega)
    exact haOdd.mul (ih (fun p hp => hS (Finset.mem_insert_of_mem hp)))

lemma T_two_eq_zero (n : ℕ) : T n 2 = 0 := by
  classical
  unfold T
  have hfilt : (R n).filter (fun h => 2 ∣ h) = R n := by
    apply Finset.filter_true_of_mem
    intro h hh
    exact even_iff_two_dvd.mp (Finset.mem_filter.mp hh).2
  rw [hfilt]
  let keys : Finset ℕ := (R n).image (Nat.log 2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.log 2) (t := keys)
    (fun h hh => Finset.mem_image_of_mem _ hh)]
  apply Finset.sum_eq_zero
  intro k hk
  let J := (R n).filter (fun h => Nat.log 2 h = k)
  change ∑ h ∈ J, (V n h - avgV n h) = 0
  have hne : J.Nonempty := by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨h, Finset.mem_filter.mpr ⟨hh, rfl⟩⟩
  have hcard : (J.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
  have hconst : ∀ h ∈ J, avgV n h = (∑ j ∈ J, V n j) / (J.card : ℝ) := by
    intro h hh
    have hlog : Nat.log 2 h = k := (Finset.mem_filter.mp hh).2
    simp only [avgV, J, hlog]
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ hcard, sub_self]

lemma main_sum_le_T (n : ℕ) :
    |∑ h ∈ R n, (M n h - W h) * (V n h - avgV n h)| ≤
      ∑ d0 ∈ d0Set, (2 : ℝ) *
        (|T n (2 * d0)| +
          ∑ S ∈ (primes7 (L n)).powerset, coeffS S * |T n (2 * d0 * prodS S)|) := by
  classical
  have hsplit :
      (∑ h ∈ R n, (M n h - W h) * (V n h - avgV n h)) =
        An n * (∑ d0 ∈ d0Set, w0 d0 *
          ∑ S ∈ (primes7 (L n)).powerset, coeffS S * T n (2 * d0 * prodS S)) -
        ∑ d0 ∈ d0Set, w0 d0 * T n (2 * d0) := by
    have h1 : (∑ h ∈ R n, (M n h - W h) * (V n h - avgV n h)) =
        (∑ h ∈ R n, M n h * (V n h - avgV n h)) -
        (∑ h ∈ R n, W h * (V n h - avgV n h)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro h _
      ring
    rw [h1]
    have hW : (∑ h ∈ R n, W h * (V n h - avgV n h)) =
        ∑ d0 ∈ d0Set, w0 d0 * T n (2 * d0) := by
      calc
        (∑ h ∈ R n, W h * (V n h - avgV n h))
            = ∑ h ∈ R n, ∑ d0 ∈ d0Set,
                w0 d0 * (if (2 * d0) ∣ h then (V n h - avgV n h) else 0) := by
              apply Finset.sum_congr rfl
              intro h hh
              have he : 2 ∣ h := even_iff_two_dvd.mp (Finset.mem_filter.mp hh).2
              rw [W_eq_sum_d0 h he, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro d0 _
              split_ifs <;> ring
        _ = ∑ d0 ∈ d0Set, ∑ h ∈ R n,
              w0 d0 * (if (2 * d0) ∣ h then (V n h - avgV n h) else 0) := Finset.sum_comm
        _ = ∑ d0 ∈ d0Set, w0 d0 * T n (2 * d0) := by
              apply Finset.sum_congr rfl
              intro d0 _
              rw [← Finset.mul_sum, ← Finset.sum_filter]
              rfl
    have hM : (∑ h ∈ R n, M n h * (V n h - avgV n h)) =
        An n * ∑ d0 ∈ d0Set, w0 d0 *
          ∑ S ∈ (primes7 (L n)).powerset, coeffS S * T n (2 * d0 * prodS S) := by
      calc
        (∑ h ∈ R n, M n h * (V n h - avgV n h))
            = ∑ h ∈ R n, An n * ∑ d0 ∈ d0Set, w0 d0 *
                ∑ S ∈ (primes7 (L n)).powerset,
                  coeffS S * (if (2 * d0 * prodS S) ∣ h then (V n h - avgV n h) else 0) := by
              apply Finset.sum_congr rfl
              intro h hh
              have he : 2 ∣ h := even_iff_two_dvd.mp (Finset.mem_filter.mp hh).2
              unfold M
              rw [prod_localFactor_expand n h, W_eq_sum_d0 h he]
              rw [show (∑ d0 ∈ d0Set, w0 d0 * if 2 * d0 ∣ h then (1 : ℝ) else 0) *
                    (An n * ∑ S ∈ (primes7 (L n)).powerset, if prodS S ∣ h then coeffS S else 0) *
                    (V n h - avgV n h) =
                  An n * ((∑ d0 ∈ d0Set, w0 d0 * if 2 * d0 ∣ h then (1 : ℝ) else 0) *
                    ((∑ S ∈ (primes7 (L n)).powerset, if prodS S ∣ h then coeffS S else 0) *
                      (V n h - avgV n h))) by ring]
              congr 1
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro d0 hd0
              rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro S hS
              have hcop := coprime_two_d0_prodS (L n) d0 hd0 S (Finset.mem_powerset.mp hS)
              have hdvd : (2 * d0 * prodS S) ∣ h ↔ (2 * d0) ∣ h ∧ prodS S ∣ h := by
                constructor
                · intro hm
                  exact ⟨dvd_trans (dvd_mul_right _ _) hm, dvd_trans (dvd_mul_left _ _) hm⟩
                · rintro ⟨h1, h2⟩
                  exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
              by_cases h1 : (2 * d0) ∣ h <;> by_cases h2 : prodS S ∣ h <;>
                simp [hdvd, h1, h2] <;> ring
        _ = An n * ∑ h ∈ R n, ∑ d0 ∈ d0Set, w0 d0 *
              ∑ S ∈ (primes7 (L n)).powerset,
                coeffS S * (if (2 * d0 * prodS S) ∣ h then (V n h - avgV n h) else 0) := by
              rw [Finset.mul_sum]
        _ = An n * ∑ d0 ∈ d0Set, w0 d0 *
              ∑ S ∈ (primes7 (L n)).powerset, coeffS S * T n (2 * d0 * prodS S) := by
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro d0 _
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              apply Finset.sum_congr rfl
              intro S _
              rw [← Finset.mul_sum, ← Finset.sum_filter]
              rfl
    rw [hM, hW]
  rw [hsplit]
  have hAn := An_bounds n
  calc
    |An n * (∑ d0 ∈ d0Set, w0 d0 *
        ∑ S ∈ (primes7 (L n)).powerset, coeffS S * T n (2 * d0 * prodS S)) -
      ∑ d0 ∈ d0Set, w0 d0 * T n (2 * d0)|
        ≤ |An n * (∑ d0 ∈ d0Set, w0 d0 *
            ∑ S ∈ (primes7 (L n)).powerset, coeffS S * T n (2 * d0 * prodS S))| +
          |∑ d0 ∈ d0Set, w0 d0 * T n (2 * d0)| := abs_sub _ _
    _ ≤ 1 * |∑ d0 ∈ d0Set, w0 d0 *
            ∑ S ∈ (primes7 (L n)).powerset, coeffS S * T n (2 * d0 * prodS S)| +
          |∑ d0 ∈ d0Set, w0 d0 * T n (2 * d0)| := by
          rw [abs_mul, abs_of_nonneg hAn.1]
          gcongr
          exact hAn.2
    _ ≤ (∑ d0 ∈ d0Set, |w0 d0 *
            ∑ S ∈ (primes7 (L n)).powerset, coeffS S * T n (2 * d0 * prodS S)|) +
          ∑ d0 ∈ d0Set, |w0 d0 * T n (2 * d0)| := by
          rw [one_mul]
          exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ d0 ∈ d0Set, (|w0 d0 * T n (2 * d0)| +
          |w0 d0 * ∑ S ∈ (primes7 (L n)).powerset, coeffS S * T n (2 * d0 * prodS S)|) := by
          rw [add_comm, ← Finset.sum_add_distrib]
    _ ≤ ∑ d0 ∈ d0Set, (2 : ℝ) *
          (|T n (2 * d0)| +
            ∑ S ∈ (primes7 (L n)).powerset, coeffS S * |T n (2 * d0 * prodS S)|) := by
          apply Finset.sum_le_sum
          intro d0 _
          have hw := w0_bounds d0
          rw [abs_mul, abs_mul, abs_of_nonneg hw.1, ← mul_add]
          apply mul_le_mul hw.2 _ (by positivity) (by norm_num)
          apply add_le_add le_rfl
          calc
            |∑ S ∈ (primes7 (L n)).powerset, coeffS S * T n (2 * d0 * prodS S)|
                ≤ ∑ S ∈ (primes7 (L n)).powerset, |coeffS S * T n (2 * d0 * prodS S)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ S ∈ (primes7 (L n)).powerset, coeffS S * |T n (2 * d0 * prodS S)| := by
                  apply Finset.sum_congr rfl
                  intro S hS
                  rw [abs_mul, abs_of_nonneg (coeffS_nonneg (L n) S (Finset.mem_powerset.mp hS))]

/-! ### Section 4: Dyadic blocks and geometric series cancellation near 0 and 1/2 -/

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  exact Complex.norm_exp_ofReal_mul_I _

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma E_nat_mul (m : ℕ) (x : ℝ) : E ((m : ℝ) * x) = E x ^ m := by
  induction m with
  | zero => simp [E]
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, E_add, ih, pow_succ]

lemma E_int (m : ℤ) : E (m : ℝ) = 1 := by
  unfold E
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma E_re (x : ℝ) : (E x).re = Real.cos (2 * Real.pi * x) := by
  unfold E
  rw [Complex.exp_ofReal_mul_I_re]

lemma norm_E_sub_one (x : ℝ) : ‖E x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  unfold E
  rw [show (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * x : ℝ) / 2 = Real.pi * x by ring]
  simp [Real.norm_eq_abs, abs_mul]

lemma sin_pi_lower {x : ℝ} (hx : |x| ≤ 1 / 2) : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith
  have h2 := Real.mul_le_sin (mul_nonneg hpi.le (abs_nonneg x)) h1
  have h3 : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp [hpi.ne']
  rw [h3] at h2
  have h4 : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
    rcases le_or_gt 0 x with hx0 | hx0
    · have hx1 : x ≤ 1 / 2 := by rwa [abs_of_nonneg hx0] at hx
      rw [abs_of_nonneg hx0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg hpi.le hx0) (by nlinarith))]
    · have hneg : 0 ≤ -x := by linarith
      have hx1 : -x ≤ 1 / 2 := by rwa [abs_of_neg hx0] at hx
      have hle : Real.pi * (-x) ≤ Real.pi := by nlinarith
      have hsin_neg : Real.sin (Real.pi * (-x)) = -Real.sin (Real.pi * x) := by
        rw [mul_neg, Real.sin_neg]
      rw [abs_of_neg hx0, ← abs_neg (Real.sin (Real.pi * x)), ← hsin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le hneg) hle)]
  rw [h4]
  exact h2

lemma geom_Icc_sum {z : ℂ} (hz : z ≠ 1) (a b : ℕ) (hab : a ≤ b) :
    (∑ m ∈ Finset.Icc a b, z ^ m) = (z ^ (b + 1) - z ^ a) / (z - 1) := by
  have hmul : (z - 1) * (∑ m ∈ Finset.Icc a b, z ^ m) = z ^ (b + 1) - z ^ a := by
    induction b, hab using Nat.le_induction with
    | base => simp [pow_succ]; ring
    | succ b hab ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      rw [pow_succ, pow_succ]
      ring
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hz) (by rw [mul_comm]; exact hmul)

lemma norm_geom_Icc_le_sin (a b : ℕ) (hab : a ≤ b) (x : ℝ) (hsin : Real.sin (Real.pi * x) ≠ 0) :
    ‖∑ m ∈ Finset.Icc a b, E x ^ m‖ ≤ 1 / |Real.sin (Real.pi * x)| := by
  have hz1 : E x ≠ 1 := by
    intro h
    have h0 := norm_E_sub_one x
    rw [h, sub_self, norm_zero] at h0
    have : |Real.sin (Real.pi * x)| = 0 := by linarith
    exact hsin (abs_eq_zero.mp this)
  rw [geom_Icc_sum hz1 a b hab, norm_div, norm_E_sub_one]
  have hnum : ‖E x ^ (b + 1) - E x ^ a‖ ≤ 2 := by
    calc
      ‖E x ^ (b + 1) - E x ^ a‖ ≤ ‖E x ^ (b + 1)‖ + ‖E x ^ a‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, norm_E]; norm_num
  have hpos : 0 < |Real.sin (Real.pi * x)| := abs_pos.mpr hsin
  calc
    ‖E x ^ (b + 1) - E x ^ a‖ / (2 * |Real.sin (Real.pi * x)|)
        ≤ 2 / (2 * |Real.sin (Real.pi * x)|) :=
          div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / |Real.sin (Real.pi * x)| := by field_simp

lemma abs_cos_Icc_le_norm (a b : ℕ) (x : ℝ) :
    |∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * (m : ℝ) * x)| ≤
      ‖∑ m ∈ Finset.Icc a b, E x ^ m‖ := by
  have hre : (∑ m ∈ Finset.Icc a b, E x ^ m).re =
      ∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * (m : ℝ) * x) := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [← E_nat_mul, E_re]
    ring_nf
  rw [← hre]
  exact Complex.abs_re_le_norm _

def FJ (a b q : ℕ) (t : ℝ) : ℝ :=
  let a' := (a + q - 1) / q
  let b' := b / q
  let N := (Finset.Icc a' b').card
  let M := (Finset.Icc a b).card
  (∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)) -
    ((N : ℝ) / (M : ℝ)) * (∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t))

lemma continuous_FJ (a b q : ℕ) : Continuous (FJ a b q) := by
  unfold FJ
  fun_prop

lemma mult_card_approx (a b q : ℕ) (hab : a ≤ b) (hq : 1 ≤ q) :
    let a' := (a + q - 1) / q
    let b' := b / q
    let N := (Finset.Icc a' b').card
    let M := (Finset.Icc a b).card
    |((q * N : ℕ) : ℝ) - (M : ℝ)| ≤ (q : ℝ) := by
  intro a' b' N M
  have hM : M = b + 1 - a := Nat.card_Icc a b
  have ha1 : a ≤ q * a' := by
    dsimp [a']
    have hdiv := Nat.div_add_mod (a + q - 1) q
    have hmod := Nat.mod_lt (a + q - 1) (by omega : 0 < q)
    omega
  have ha2 : q * a' ≤ a + q - 1 := by
    dsimp [a']
    exact Nat.mul_div_le (a + q - 1) q
  have hb1 : q * b' ≤ b := Nat.mul_div_le b q
  have hb2 : b + 1 ≤ q * (b' + 1) := by
    dsimp [b']
    have hdiv := Nat.div_add_mod b q
    have hmod := Nat.mod_lt b (by omega : 0 < q)
    nlinarith
  have hb3 : q * (b' + 1) ≤ b + q := by
    dsimp [b']
    have := Nat.mul_div_le b q
    nlinarith
  by_cases hle : a' ≤ b'
  · have hN : N = b' + 1 - a' := Nat.card_Icc a' b'
    have hqN : q * N = q * (b' + 1) - q * a' := by
      rw [hN, Nat.mul_sub_left_distrib]
    have h1 : q * N ≤ M + q := by omega
    have h2 : M ≤ q * N + q := by omega
    rw [abs_le]
    constructor <;> (have : ((q * N : ℕ) : ℝ) ≤ (M : ℝ) + (q : ℝ) := by exact_mod_cast h1;
                     have : (M : ℝ) ≤ ((q * N : ℕ) : ℝ) + (q : ℝ) := by exact_mod_cast h2;
                     linarith)
  · have hN : N = 0 := by
      dsimp [N]
      exact Finset.card_eq_zero.mpr (Finset.Icc_eq_empty hle)
    have hlt : b' + 1 ≤ a' := by omega
    have hMle : M ≤ q := by
      have : q * (b' + 1) ≤ q * a' := Nat.mul_le_mul_left q hlt
      omega
    rw [hN, Nat.mul_zero, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]
    exact_mod_cast hMle

lemma near_zero_half_bound (a b q : ℕ) (hab : a ≤ b) (hq : 1 ≤ q) (t : ℝ)
    (ht : ∃ m : ℤ, |2 * t - (m : ℝ)| ≤ 1 / (2 * (q : ℝ))) :
    |FJ a b q t| ≤ 2 * Real.pi + 1 := by
  obtain ⟨mInt, hmInt⟩ := ht
  set θ : ℝ := 2 * t - (mInt : ℝ)
  have hθ : |θ| ≤ 1 / (2 * (q : ℝ)) := hmInt
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set a' := (a + q - 1) / q
  set b' := b / q
  set N := (Finset.Icc a' b').card
  set M := (Finset.Icc a b).card
  have hMpos : 0 < M := by
    dsimp [M]
    rw [Nat.card_Icc]
    omega
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hcos_shift (k : ℕ) :
      Real.cos (2 * Real.pi * ((2 * k : ℕ) : ℝ) * t) = Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
    have h1 : 2 * Real.pi * ((2 * k : ℕ) : ℝ) * t =
        2 * Real.pi * (k : ℝ) * θ + ((k : ℤ) * mInt : ℤ) * (2 * Real.pi) := by
      dsimp [θ]
      push_cast
      ring
    rw [h1, Real.cos_add_int_mul_two_pi]
  have hcos_shift_q (j : ℕ) :
      Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t) =
        Real.cos (2 * Real.pi * ((q * j : ℕ) : ℝ) * θ) := by
    have heq : 2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t =
        2 * Real.pi * ((2 * (q * j) : ℕ) : ℝ) * t := by push_cast; ring
    rw [heq, hcos_shift (q * j)]
  have hFJ : FJ a b q t =
      (∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((q * j : ℕ) : ℝ) * θ)) -
        ((N : ℝ) / (M : ℝ)) * (∑ k ∈ Finset.Icc a b, Real.cos (2 * Real.pi * (k : ℝ) * θ)) := by
    unfold FJ
    dsimp only [a', b', N, M]
    simp only [hcos_shift_q, hcos_shift]
  rw [hFJ]
  by_cases hθ0 : θ = 0
  · simp only [hθ0, mul_zero, Real.cos_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    change |(N : ℝ) - (N : ℝ) / (M : ℝ) * (M : ℝ)| ≤ _
    rw [div_mul_cancel₀ _ hMr.ne', sub_self, abs_zero]
    linarith [Real.pi_pos]
  by_cases hle : a' ≤ b'
  · set z : ℂ := E θ
    have hz_norm : ‖z‖ = 1 := norm_E θ
    have hθpos : 0 < |θ| := abs_pos.mpr hθ0
    have hqθ_le : |((q : ℝ) * θ)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hqp]
      have h1 := mul_le_mul_of_nonneg_left hθ hqp.le
      have h2 : (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 / 2 := by field_simp [hqp.ne']
      linarith
    have hz_q_lb : 4 * (q : ℝ) * |θ| ≤ ‖z ^ q - 1‖ := by
      rw [← E_nat_mul, norm_E_sub_one]
      have hsin := sin_pi_lower hqθ_le
      rw [abs_mul, abs_of_pos hqp] at hsin
      linarith
    have hzq_ne : z ^ q ≠ 1 := by
      intro h
      rw [h, sub_self, norm_zero] at hz_q_lb
      nlinarith
    have hz_ne : z ≠ 1 := fun h => hzq_ne (by rw [h, one_pow])
    have hS1 : (∑ k ∈ Finset.Icc a b, z ^ k) = (z ^ (b + 1) - z ^ a) / (z - 1) :=
      geom_Icc_sum hz_ne a b hab
    have hSq : (∑ j ∈ Finset.Icc a' b', (z ^ q) ^ j) =
        ((z ^ q) ^ (b' + 1) - (z ^ q) ^ a') / (z ^ q - 1) :=
      geom_Icc_sum hzq_ne a' b' hle
    have hRe : ((∑ j ∈ Finset.Icc a' b', (z ^ q) ^ j) -
        (((N : ℝ) / (M : ℝ) : ℝ) : ℂ) * (∑ k ∈ Finset.Icc a b, z ^ k)).re =
        (∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((q * j : ℕ) : ℝ) * θ)) -
        ((N : ℝ) / (M : ℝ)) * (∑ k ∈ Finset.Icc a b, Real.cos (2 * Real.pi * (k : ℝ) * θ)) := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.re_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        rw [← pow_mul, ← E_nat_mul, E_re]
        ring_nf
      · congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [← E_nat_mul, E_re]
        ring_nf
    rw [← hRe]
    apply (Complex.abs_re_le_norm _).trans
    set S1 : ℂ := ∑ k ∈ Finset.Icc a b, z ^ k
    set Sq : ℂ := ∑ j ∈ Finset.Icc a' b', (z ^ q) ^ j
    have hS1_norm : ‖S1‖ ≤ (M : ℝ) := by
      calc
        ‖S1‖ ≤ ∑ k ∈ Finset.Icc a b, ‖z ^ k‖ := norm_sum_le _ _
        _ = (M : ℝ) := by simp [norm_pow, hz_norm, M]
    have hdiff_coeff : ‖(((1 : ℝ) / (q : ℝ) - (N : ℝ) / (M : ℝ) : ℝ) : ℂ) * S1‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have happrox := mult_card_approx a b q hab hq
      have hqM : |(1 : ℝ) / (q : ℝ) - (N : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
        rw [div_sub_div _ _ hqp.ne' hMr.ne', abs_div, abs_of_pos (mul_pos hqp hMr)]
        rw [div_le_div_iff₀ (mul_pos hqp hMr) hMr]
        have hcast : |(1 : ℝ) * (M : ℝ) - (q : ℝ) * (N : ℝ)| = |((q * N : ℕ) : ℝ) - (M : ℝ)| := by
          rw [abs_sub_comm]; push_cast; ring_nf
        rw [hcast]
        nlinarith [happrox]
      calc
        |(1 : ℝ) / (q : ℝ) - (N : ℝ) / (M : ℝ)| * ‖S1‖ ≤ (1 / (M : ℝ)) * (M : ℝ) :=
          mul_le_mul hqM hS1_norm (norm_nonneg _) (by positivity)
        _ = 1 := one_div_mul_cancel hMr.ne'
    have hdecomp : Sq - (((N : ℝ) / (M : ℝ) : ℝ) : ℂ) * S1 =
        (Sq - ((1 : ℝ) / (q : ℝ) : ℂ) * S1) +
        ((((1 : ℝ) / (q : ℝ) - (N : ℝ) / (M : ℝ) : ℝ) : ℂ) * S1) := by
      push_cast; ring
    rw [hdecomp]
    apply (norm_add_le _ _).trans
    refine le_trans (add_le_add ?_ hdiff_coeff) le_rfl
    have hz_pow_diff (r : ℕ) (hr : r ≤ q) : ‖z ^ r - 1‖ ≤ 2 * Real.pi * (q : ℝ) * |θ| := by
      rw [← E_nat_mul, norm_E_sub_one]
      have hsin : |Real.sin (Real.pi * ((r : ℝ) * θ))| ≤ |Real.pi * ((r : ℝ) * θ)| :=
        Real.abs_sin_le_abs
      have hrr : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr
      calc
        2 * |Real.sin (Real.pi * ((r : ℝ) * θ))| ≤ 2 * |Real.pi * ((r : ℝ) * θ)| := by linarith
        _ = 2 * Real.pi * (r : ℝ) * |θ| := by
          rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg r)]
          ring
        _ ≤ 2 * Real.pi * (q : ℝ) * |θ| := by
          have : 0 ≤ 2 * Real.pi * |θ| := by positivity
          nlinarith
    have ha1 : a ≤ q * a' := by
      dsimp only [a']
      have hdiv := Nat.div_add_mod (a + q - 1) q
      have hmod := Nat.mod_lt (a + q - 1) (by omega : 0 < q)
      omega
    have ha2 : q * a' - a ≤ q := by
      dsimp only [a']
      have := Nat.mul_div_le (a + q - 1) q
      omega
    have hb1 : b + 1 ≤ q * (b' + 1) := by
      dsimp only [b']
      have hdiv := Nat.div_add_mod b q
      have hmod := Nat.mod_lt b (by omega : 0 < q)
      nlinarith
    have hb2 : q * (b' + 1) - (b + 1) ≤ q := by
      dsimp only [b']
      rw [mul_add, mul_one]
      have := Nat.mul_div_le b q
      omega
    have hident : Sq - ((1 : ℝ) / (q : ℝ) : ℂ) * S1 =
        (z ^ (q * (b' + 1)) - z ^ (b + 1)) / (z ^ q - 1) -
        (z ^ (q * a') - z ^ a) / (z ^ q - 1) +
        (z ^ (b + 1) - z ^ a) * ((∑ j ∈ Finset.range q, (1 - z ^ j)) / ((q : ℂ) * (z ^ q - 1))) := by
      have hzq_fact : z ^ q - 1 = (z - 1) * ∑ j ∈ Finset.range q, z ^ j := by
        rw [mul_comm, geom_sum_mul]
      have hsum_one : (∑ j ∈ Finset.range q, ((1 : ℂ) - z ^ j)) =
          (q : ℂ) - ∑ j ∈ Finset.range q, z ^ j := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hz1C : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne
      have hzqC : z ^ q - 1 ≠ 0 := sub_ne_zero.mpr hzq_ne
      change Sq - ((1 : ℂ) / (q : ℂ)) * S1 = _
      rw [hSq, hS1, ← pow_mul, ← pow_mul, hsum_one]
      have hfrac : (1 : ℂ) / (z ^ q - 1) - 1 / ((q : ℂ) * (z - 1)) =
          ((q : ℂ) - ∑ j ∈ Finset.range q, z ^ j) / ((q : ℂ) * (z ^ q - 1)) := by
        field_simp [hqC, hz1C, hzqC]
        rw [hzq_fact]
        ring
      calc
        (z ^ (q * (b' + 1)) - z ^ (q * a')) / (z ^ q - 1) -
            1 / (q : ℂ) * ((z ^ (b + 1) - z ^ a) / (z - 1))
            = (z ^ (q * (b' + 1)) - z ^ (b + 1)) / (z ^ q - 1) -
              (z ^ (q * a') - z ^ a) / (z ^ q - 1) +
              (z ^ (b + 1) - z ^ a) * (1 / (z ^ q - 1) - 1 / ((q : ℂ) * (z - 1))) := by
              field_simp [hqC, hz1C, hzqC]
              ring
        _ = _ := by rw [hfrac]
    rw [hident]
    have hden_pos : 0 < 4 * (q : ℝ) * |θ| := by positivity
    have hterm1 : ‖(z ^ (q * (b' + 1)) - z ^ (b + 1)) / (z ^ q - 1)‖ ≤ Real.pi / 2 := by
      have hpow : z ^ (q * (b' + 1)) - z ^ (b + 1) =
          z ^ (b + 1) * (z ^ (q * (b' + 1) - (b + 1)) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hb1]
      rw [hpow, norm_div, norm_mul, norm_pow, hz_norm, one_pow, one_mul]
      calc
        ‖z ^ (q * (b' + 1) - (b + 1)) - 1‖ / ‖z ^ q - 1‖
            ≤ (2 * Real.pi * (q : ℝ) * |θ|) / (4 * (q : ℝ) * |θ|) :=
              div_le_div₀ (by positivity) (hz_pow_diff _ hb2) hden_pos hz_q_lb
        _ = Real.pi / 2 := by field_simp [hqp.ne', hθpos.ne']; ring
    have hterm2 : ‖(z ^ (q * a') - z ^ a) / (z ^ q - 1)‖ ≤ Real.pi / 2 := by
      have hpow : z ^ (q * a') - z ^ a = z ^ a * (z ^ (q * a' - a) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le ha1]
      rw [hpow, norm_div, norm_mul, norm_pow, hz_norm, one_pow, one_mul]
      calc
        ‖z ^ (q * a' - a) - 1‖ / ‖z ^ q - 1‖
            ≤ (2 * Real.pi * (q : ℝ) * |θ|) / (4 * (q : ℝ) * |θ|) :=
              div_le_div₀ (by positivity) (hz_pow_diff _ ha2) hden_pos hz_q_lb
        _ = Real.pi / 2 := by field_simp [hqp.ne', hθpos.ne']; ring
    have hterm3 : ‖(z ^ (b + 1) - z ^ a) *
        ((∑ j ∈ Finset.range q, (1 - z ^ j)) / ((q : ℂ) * (z ^ q - 1)))‖ ≤ Real.pi := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
      have hfac1 : ‖z ^ (b + 1) - z ^ a‖ ≤ 2 := by
        calc
          _ ≤ ‖z ^ (b + 1)‖ + ‖z ^ a‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_pow, norm_pow, hz_norm]; norm_num
      have hfac2 : ‖∑ j ∈ Finset.range q, (1 - z ^ j)‖ ≤
          (q : ℝ) * (2 * Real.pi * (q : ℝ) * |θ|) := by
        calc
          _ ≤ ∑ j ∈ Finset.range q, ‖(1 : ℂ) - z ^ j‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range q, (2 * Real.pi * (q : ℝ) * |θ|) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [norm_sub_rev]
            exact hz_pow_diff j (le_of_lt (Finset.mem_range.mp hj))
          _ = (q : ℝ) * (2 * Real.pi * (q : ℝ) * |θ|) := by simp
      have hden3 : (q : ℝ) * (4 * (q : ℝ) * |θ|) ≤ (q : ℝ) * ‖z ^ q - 1‖ :=
        mul_le_mul_of_nonneg_left hz_q_lb hqp.le
      have hquot : ‖∑ j ∈ Finset.range q, (1 - z ^ j)‖ / ((q : ℝ) * ‖z ^ q - 1‖) ≤ Real.pi / 2 := by
        calc
          _ ≤ ((q : ℝ) * (2 * Real.pi * (q : ℝ) * |θ|)) / ((q : ℝ) * (4 * (q : ℝ) * |θ|)) :=
            div_le_div₀ (by positivity) hfac2 (mul_pos hqp hden_pos) hden3
          _ = Real.pi / 2 := by field_simp [hqp.ne', hθpos.ne']; ring
      calc
        _ ≤ 2 * (Real.pi / 2) := mul_le_mul hfac1 hquot (by positivity) (by norm_num)
        _ = Real.pi := by ring
    calc
      ‖(z ^ (q * (b' + 1)) - z ^ (b + 1)) / (z ^ q - 1) -
          (z ^ (q * a') - z ^ a) / (z ^ q - 1) +
          (z ^ (b + 1) - z ^ a) *
            ((∑ j ∈ Finset.range q, (1 - z ^ j)) / ((q : ℂ) * (z ^ q - 1)))‖
          ≤ ‖(z ^ (q * (b' + 1)) - z ^ (b + 1)) / (z ^ q - 1) -
              (z ^ (q * a') - z ^ a) / (z ^ q - 1)‖ +
            ‖(z ^ (b + 1) - z ^ a) *
              ((∑ j ∈ Finset.range q, (1 - z ^ j)) / ((q : ℂ) * (z ^ q - 1)))‖ :=
            norm_add_le _ _
      _ ≤ (‖(z ^ (q * (b' + 1)) - z ^ (b + 1)) / (z ^ q - 1)‖ +
            ‖(z ^ (q * a') - z ^ a) / (z ^ q - 1)‖) +
            ‖(z ^ (b + 1) - z ^ a) *
              ((∑ j ∈ Finset.range q, (1 - z ^ j)) / ((q : ℂ) * (z ^ q - 1)))‖ := by
            exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (Real.pi / 2 + Real.pi / 2) + Real.pi := by linarith
      _ = 2 * Real.pi := by ring
  · have hEmpty : Finset.Icc a' b' = ∅ := Finset.Icc_eq_empty hle
    have hN0 : N = 0 := by dsimp only [N]; rw [hEmpty]; simp
    simp only [hEmpty, Finset.sum_empty, hN0, Nat.cast_zero, zero_div, zero_mul, sub_zero, abs_zero]
    linarith [Real.pi_pos]

lemma far_second_term_bound (a b q : ℕ) (hab : a ≤ b) (hq : 1 ≤ q) (t : ℝ)
    (ht : ∀ m : ℤ, 1 / (2 * (q : ℝ)) < |2 * t - (m : ℝ)|) :
    let a' := (a + q - 1) / q
    let b' := b / q
    let N := (Finset.Icc a' b').card
    let M := (Finset.Icc a b).card
    ((N : ℝ) / (M : ℝ)) *
      |∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t)| ≤ 2 := by
  intro a' b' N M
  have hMpos : 0 < M := by dsimp [M]; rw [Nat.card_Icc]; omega
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  by_cases hMq : M < q
  · have happrox := mult_card_approx a b q hab hq
    have hNle : N ≤ 1 := by
      have h1 : ((q * N : ℕ) : ℝ) ≤ (M : ℝ) + (q : ℝ) := by linarith [(abs_le.mp happrox).2]
      have h2 : q * N ≤ M + q := by exact_mod_cast h1
      have : q * N < 2 * q := by omega
      nlinarith
    have hsum : |∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t)| ≤ (M : ℝ) := by
      calc
        _ ≤ ∑ m ∈ Finset.Icc a b, |Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Icc a b, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
        _ = (M : ℝ) := by simp [M]
    calc
      ((N : ℝ) / (M : ℝ)) * _ ≤ ((N : ℝ) / (M : ℝ)) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (N : ℝ) := div_mul_cancel₀ _ hMr.ne'
      _ ≤ 2 := by exact_mod_cast (show N ≤ 2 by omega)
  · have hqM : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show q ≤ M by omega)
    have happrox := mult_card_approx a b q hab hq
    have hNM : (N : ℝ) / (M : ℝ) ≤ 2 / (q : ℝ) := by
      rw [div_le_div_iff₀ hMr hqp]
      have h1 : ((q * N : ℕ) : ℝ) ≤ (M : ℝ) + (q : ℝ) := by linarith [(abs_le.mp happrox).2]
      push_cast at h1
      nlinarith
    let m0 : ℤ := ⌊2 * t + 1 / 2⌋
    have hm1 : (m0 : ℝ) ≤ 2 * t + 1 / 2 := Int.floor_le _
    have hm2 : 2 * t + 1 / 2 < (m0 : ℝ) + 1 := Int.lt_floor_add_one _
    have hdist_le : |2 * t - (m0 : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hdist_gt : 1 / (2 * (q : ℝ)) < |2 * t - (m0 : ℝ)| := ht m0
    have hsin_eq : |Real.sin (Real.pi * (2 * t))| = |Real.sin (Real.pi * (2 * t - (m0 : ℝ)))| := by
      have heq : Real.pi * (2 * t) = Real.pi * (2 * t - (m0 : ℝ)) + (m0 : ℝ) * Real.pi := by ring
      rw [heq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hsin_lb : 1 / (q : ℝ) < |Real.sin (Real.pi * (2 * t))| := by
      rw [hsin_eq]
      have hs := sin_pi_lower hdist_le
      have : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by ring
      linarith
    have hsin_ne : Real.sin (Real.pi * (2 * t)) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hsin_lb
      linarith [div_pos zero_lt_one hqp]
    have hsum_eq : (∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t)) =
        ∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * (m : ℝ) * (2 * t)) := by
      apply Finset.sum_congr rfl
      intro m _
      congr 1
      push_cast
      ring
    have hsum_le : |∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t)| ≤ (q : ℝ) := by
      rw [hsum_eq]
      calc
        _ ≤ ‖∑ m ∈ Finset.Icc a b, E (2 * t) ^ m‖ := abs_cos_Icc_le_norm a b (2 * t)
        _ ≤ 1 / |Real.sin (Real.pi * (2 * t))| := norm_geom_Icc_le_sin a b hab (2 * t) hsin_ne
        _ ≤ 1 / (1 / (q : ℝ)) := one_div_le_one_div_of_le (div_pos zero_lt_one hqp) hsin_lb.le
        _ = (q : ℝ) := one_div_one_div (q : ℝ)
    calc
      ((N : ℝ) / (M : ℝ)) * _ ≤ (2 / (q : ℝ)) * (q : ℝ) :=
        mul_le_mul hNM hsum_le (abs_nonneg _) (by positivity)
      _ = 2 := div_mul_cancel₀ _ hqp.ne'

/-! ### Section 5: Orbit bound, shifted exponential Markov, and Regime 1 -/

lemma orbit_block_hit (q k j0 : ℕ) (hq : 3 ≤ q) (hodd : Odd q) (hndvd : ¬ q ∣ k) :
    ∃ i < Nat.log 2 q,
      Real.cos (2 * Real.pi * ((2 ^ (j0 + i) * k : ℕ) : ℝ) / (q : ℝ)) ≤ 0 := by
  let r := Nat.log 2 q
  have hr : 1 ≤ r := Nat.le_log_of_pow_le (by decide) (by omega)
  let a : ℕ → ℕ := fun i => (2 ^ (j0 + i) * k) % q
  let d : ℕ → ℕ := fun i => min (a i) (q - a i)
  have ha_pos (i : ℕ) : 0 < a i := by
    by_contra h0
    dsimp only [a] at h0
    have hmod0 : (2 ^ (j0 + i) * k) % q = 0 := by omega
    have hdvd : q ∣ 2 ^ (j0 + i) * k := Nat.dvd_of_mod_eq_zero hmod0
    have hcop : Nat.Coprime q (2 ^ (j0 + i)) := by
      have hcop2 : Nat.Coprime q 2 := Nat.coprime_two_right.mpr hodd
      exact hcop2.pow_right (j0 + i)
    exact hndvd (hcop.dvd_of_dvd_mul_left hdvd)
  have ha_lt (i : ℕ) : a i < q := Nat.mod_lt _ (by omega)
  have hd_pos (i : ℕ) : 1 ≤ d i := by
    have := ha_pos i
    have := ha_lt i
    dsimp [d]
    omega
  have ha_step (i : ℕ) : a (i + 1) = (2 * a i) % q := by
    dsimp [a]
    rw [show j0 + (i + 1) = (j0 + i) + 1 by omega, pow_succ,
      show 2 ^ (j0 + i) * 2 * k = 2 * (2 ^ (j0 + i) * k) by ring, Nat.mul_mod,
      Nat.mod_eq_of_lt (show 2 < q by omega)]
  have hex : ∃ i < r, q ≤ 4 * d i := by
    by_contra hall
    push_neg at hall
    have hind : ∀ i < r, d i = 2 ^ i * d 0 := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hdi : 4 * d i < q := hall i (by omega)
        have hstep : d (i + 1) = 2 * d i := by
          have hai_lt := ha_lt i
          have hst := ha_step i
          dsimp [d] at hdi ⊢
          rcases le_or_gt (a i) (q - a i) with h | h
          · rw [min_eq_left h] at hdi
            have h2a : 2 * a i < q := by omega
            rw [hst, Nat.mod_eq_of_lt h2a]
            omega
          · rw [min_eq_right h.le] at hdi
            have h2a : 2 * a i = q + (2 * a i - q) := by omega
            have hrem : 2 * a i - q < q := by omega
            have hmod : (2 * a i) % q = 2 * a i - q := by
              conv_lhs => rw [h2a]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrem]
            rw [hst, hmod]
            omega
        rw [hstep, ih (by omega), pow_succ]
        ring
    have hlast := hind (r - 1) (by omega)
    have hlt := hall (r - 1) (by omega)
    have hpow : q < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
    have h4 : 2 ^ (r + 1) = 4 * 2 ^ (r - 1) := by
      have : r + 1 = (r - 1) + 2 := by omega
      rw [this, pow_add]
      ring
    have hd0 : 1 ≤ d 0 := hd_pos 0
    have hmul : 2 ^ (r - 1) ≤ 2 ^ (r - 1) * d 0 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨i, hi, hqi⟩ := hex
  refine ⟨i, hi, ?_⟩
  have hcos_mod : Real.cos (2 * Real.pi * ((2 ^ (j0 + i) * k : ℕ) : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * (a i : ℝ) / (q : ℝ)) := by
    have hdiv := Nat.div_add_mod (2 ^ (j0 + i) * k) q
    have hqp : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have heq : 2 * Real.pi * ((2 ^ (j0 + i) * k : ℕ) : ℝ) / (q : ℝ) =
        2 * Real.pi * (a i : ℝ) / (q : ℝ) + (((2 ^ (j0 + i) * k) / q : ℕ) : ℝ) * (2 * Real.pi) := by
      have hcast : ((2 ^ (j0 + i) * k : ℕ) : ℝ) =
          (q : ℝ) * (((2 ^ (j0 + i) * k) / q : ℕ) : ℝ) + (a i : ℝ) := by
        exact_mod_cast hdiv.symm
      rw [hcast]
      field_simp [hqp]
      ring
    rw [heq, Real.cos_add_nat_mul_two_pi]
  rw [hcos_mod]
  have hcos_d : Real.cos (2 * Real.pi * (a i : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * (d i : ℝ) / (q : ℝ)) := by
    dsimp [d]
    rcases le_or_gt (a i) (q - a i) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h.le]
      have hqp : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hsub : ((q - a i : ℕ) : ℝ) = (q : ℝ) - (a i : ℝ) :=
        Nat.cast_sub (le_of_lt (ha_lt i))
      have heq : 2 * Real.pi * (((q - a i : ℕ) : ℝ)) / (q : ℝ) =
          2 * Real.pi - 2 * Real.pi * (a i : ℝ) / (q : ℝ) := by
        rw [hsub]
        field_simp [hqp]
      rw [heq, Real.cos_two_pi_sub]
  rw [hcos_d]
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlo : Real.pi / 2 ≤ 2 * Real.pi * (d i : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqp]
    have h1 : (q : ℝ) ≤ 4 * (d i : ℝ) := by exact_mod_cast hqi
    nlinarith [Real.pi_pos]
  have hhi : 2 * Real.pi * (d i : ℝ) / (q : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hqp]
    have h1 : 2 * d i ≤ q := by dsimp [d]; omega
    have h2 : 2 * (d i : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
    nlinarith [Real.pi_pos]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo (hhi.trans (by linarith [Real.pi_pos]))

lemma packet_rat_le (q k m : ℕ) (hq : 3 ≤ q) (hodd : Odd q) (hndvd : ¬ q ∣ k) :
    packet m ((k : ℝ) / (2 * (q : ℝ))) ≤ (m : ℝ) - (m : ℝ) / (Nat.log 2 q : ℝ) + 1 := by
  let r := Nat.log 2 q
  have hr : 0 < r := Nat.log_pos (by decide) (by omega)
  have hrr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hterm (j : ℕ) :
      Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * ((k : ℝ) / (2 * (q : ℝ)))) =
        Real.cos (2 * Real.pi * ((2 ^ j * k : ℕ) : ℝ) / (q : ℝ)) := by
    congr 1
    push_cast
    rw [pow_succ]
    ring
  have hblock (j0 : ℕ) :
      (∑ i ∈ Finset.range r,
        Real.cos (2 * Real.pi * ((2 ^ (j0 + i) * k : ℕ) : ℝ) / (q : ℝ))) ≤ (r : ℝ) - 1 := by
    obtain ⟨i0, hi0, hle0⟩ := orbit_block_hit q k j0 hq hodd hndvd
    have hi0mem : i0 ∈ Finset.range r := Finset.mem_range.mpr hi0
    calc
      _ ≤ ∑ i ∈ Finset.range r, if i = i0 then (0 : ℝ) else 1 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with heq
        · subst heq; exact hle0
        · exact Real.cos_le_one _
      _ = (r : ℝ) - 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        have hfilt : (Finset.range r).filter (fun i => ¬ i = i0) = (Finset.range r).erase i0 := by
          ext i; simp [and_comm]
        rw [hfilt, Finset.card_erase_of_mem hi0mem, Finset.card_range,
          Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  let blocks := m / r
  let rem := m % r
  have hm_eq : blocks * r + rem = m := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod m r
  have hsum_blocks : ∀ c : ℕ,
      (∑ j ∈ Finset.range (c * r),
        Real.cos (2 * Real.pi * ((2 ^ j * k : ℕ) : ℝ) / (q : ℝ))) ≤ (c : ℝ) * ((r : ℝ) - 1) := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul, Finset.sum_range_add]
      have hb := hblock (c * r)
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  have hfull : packet m ((k : ℝ) / (2 * (q : ℝ))) ≤
      (blocks : ℝ) * ((r : ℝ) - 1) + (rem : ℝ) := by
    unfold packet
    simp_rw [hterm]
    rw [← hm_eq, Finset.sum_range_add]
    have hrem_le : (∑ i ∈ Finset.range rem,
        Real.cos (2 * Real.pi * ((2 ^ (blocks * r + i) * k : ℕ) : ℝ) / (q : ℝ))) ≤ (rem : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range rem, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.cos_le_one _
        _ = (rem : ℝ) := by simp
    linarith [hsum_blocks blocks]
  have hcast : (blocks : ℝ) * (r : ℝ) + (rem : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
  have hrem_lt : (rem : ℝ) < (r : ℝ) := by exact_mod_cast Nat.mod_lt m hr
  have hdiv : (m : ℝ) / (r : ℝ) - 1 ≤ (blocks : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hrr]
    linarith
  linarith

lemma packet_lipschitz (m : ℕ) (t c : ℝ) (htc : |t - c| ≤ (2 : ℝ)⁻¹ ^ m) :
    |packet m t - packet m c| ≤ 4 * Real.pi := by
  unfold packet
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.range m,
        (Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t) -
          Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * c))|
        ≤ ∑ j ∈ Finset.range m,
            |Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t) -
              Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * c)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range m, 2 * Real.pi * (2 : ℝ) ^ (j + 1) * (2 : ℝ)⁻¹ ^ m := by
          apply Finset.sum_le_sum
          intro j _
          have hlip := Real.abs_cos_sub_cos_le
            (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t) (2 * Real.pi * (2 : ℝ) ^ (j + 1) * c)
          have hfac : |2 * Real.pi * (2 : ℝ) ^ (j + 1) * t -
              2 * Real.pi * (2 : ℝ) ^ (j + 1) * c| =
              2 * Real.pi * (2 : ℝ) ^ (j + 1) * |t - c| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
          rw [hfac] at hlip
          exact hlip.trans (mul_le_mul_of_nonneg_left htc (by positivity))
    _ = 2 * Real.pi * (2 : ℝ)⁻¹ ^ m * (2 * ∑ j ∈ Finset.range m, (2 : ℝ) ^ j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [pow_succ]
          ring
    _ ≤ 4 * Real.pi := by
          have hgeom : (∑ j ∈ Finset.range m, (2 : ℝ) ^ j) = (2 : ℝ) ^ m - 1 := by
            have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) m
            linarith
          rw [hgeom]
          have hinv : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
          have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
          nlinarith [Real.pi_pos]

lemma local_Aset_measure (n q k m : ℕ) (hq : 3 ≤ q) (hodd : Odd q) (hndvd : ¬ q ∣ k)
    (hm : m ≤ L n / 2) (hL : 56 * Nat.log 2 q ≤ L n) :
    (∫ t in ((k : ℝ) / (2 * (q : ℝ)) - (2 : ℝ)⁻¹ ^ m)..((k : ℝ) / (2 * (q : ℝ)) + (2 : ℝ)⁻¹ ^ m),
      (Aset n).indicator (fun _ => (1 : ℝ)) t) ≤
      2 * (2 : ℝ)⁻¹ ^ m * Real.exp (-(L n : ℝ) / (32 * (Nat.log 2 q : ℝ) ^ 2)) := by
  let r := Nat.log 2 q
  let c : ℝ := (k : ℝ) / (2 * (q : ℝ))
  let δ : ℝ := (2 : ℝ)⁻¹ ^ m
  have hr : 1 ≤ r := Nat.le_log_of_pow_le (by decide) (by omega)
  have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hmL : m ≤ L n := le_trans hm (Nat.div_le_self _ 2)
  have hLpos : 0 < L n := by unfold L; omega
  have hLr : (0 : ℝ) < (L n : ℝ) := by exact_mod_cast hLpos
  have hmr_le : (m : ℝ) ≤ (L n : ℝ) / 2 := by
    have : 2 * m ≤ L n := by omega
    have : 2 * (m : ℝ) ≤ (L n : ℝ) := by exact_mod_cast this
    linarith
  have h56 : 56 * (r : ℝ) ≤ (L n : ℝ) := by exact_mod_cast hL
  let s : ℝ := 1 / (4 * (r : ℝ))
  have hspos : 0 < s := by dsimp [s]; positivity
  let tail : ℝ → ℝ := fun t => packet (L n - m) ((2 : ℝ) ^ m * t)
  have htail_cont : Continuous tail :=
    (continuous_packet (L n - m)).comp (continuous_const.mul continuous_id)
  have hiA := intervalIntegrable_indicator_one (measurable_Aset n) (a := c - δ) (b := c + δ)
  have he_cont : Continuous (fun t =>
      Real.exp (-s * ((L n : ℝ) / (4 * (r : ℝ)))) * Real.exp (s * tail t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul htail_cont))
  have hpt : ∀ t ∈ Set.Icc (c - δ) (c + δ),
      (Aset n).indicator (fun _ => (1 : ℝ)) t ≤
        Real.exp (-s * ((L n : ℝ) / (4 * (r : ℝ)))) * Real.exp (s * tail t) := by
    intro t ht
    rw [← Real.exp_add]
    by_cases hA : t ∈ Aset n
    · rw [Set.indicator_of_mem hA]
      have hK : (L n : ℝ) / 2 < packet (L n) t := by
        change (1 / 2 : ℝ) < packet (L n) t / (L n : ℝ) at hA
        have := (lt_div_iff₀ hLr).mp hA
        linarith
      have hsp : packet (L n) t = packet m t + tail t := by
        have hadd : m + (L n - m) = L n := Nat.add_sub_of_le hmL
        conv_lhs => rw [← hadd]
        exact packet_split m (L n - m) t
      have htc : |t - c| ≤ δ := by
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hlip := (abs_le.mp (packet_lipschitz m t c htc)).2
      have hrat := packet_rat_le q k m hq hodd hndvd
      have hpi : 4 * Real.pi < 13 := by linarith [Real.pi_lt_d2]
      have hhead : packet m t ≤ (m : ℝ) - (m : ℝ) / (r : ℝ) + 14 := by linarith
      have hmargin : (L n : ℝ) / (2 * (r : ℝ)) ≤ (L n : ℝ) / 2 - (m : ℝ) + (m : ℝ) / (r : ℝ) := by
        have h1 : 0 ≤ 1 - 1 / (r : ℝ) := by
          rw [sub_nonneg, div_le_one hrpos]
          exact hrr
        have h2 : (m : ℝ) * (1 - 1 / (r : ℝ)) ≤ ((L n : ℝ) / 2) * (1 - 1 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hmr_le h1
        have h3 : ((L n : ℝ) / 2) * (1 - 1 / (r : ℝ)) = (L n : ℝ) / 2 - (L n : ℝ) / (2 * (r : ℝ)) := by
          field_simp [hrpos.ne']
        have h4 : (m : ℝ) * (1 - 1 / (r : ℝ)) = (m : ℝ) - (m : ℝ) / (r : ℝ) := by
          field_simp [hrpos.ne']
        linarith
      have h14 : (14 : ℝ) ≤ (L n : ℝ) / (4 * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hhalf : (L n : ℝ) / (2 * (r : ℝ)) = 2 * ((L n : ℝ) / (4 * (r : ℝ))) := by ring
      have htail_gt : (L n : ℝ) / (4 * (r : ℝ)) < tail t := by linarith
      exact Real.one_le_exp_iff.mpr (by nlinarith)
    · rw [Set.indicator_of_notMem hA]
      exact (Real.exp_pos _).le
  have hstep1 :
      (∫ t in (c - δ)..(c + δ), (Aset n).indicator (fun _ => (1 : ℝ)) t) ≤
        Real.exp (-s * ((L n : ℝ) / (4 * (r : ℝ)))) *
          ∫ t in (c - δ)..(c + δ), Real.exp (s * tail t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) hiA (he_cont.intervalIntegrable ..) hpt
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsub : (∫ t in (c - δ)..(c + δ), Real.exp (s * tail t)) =
      2 * δ * ∫ w in (0 : ℝ)..1, Real.exp (s * packet (L n - m) w) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun w => Real.exp (s * packet (L n - m) w)) h2m_pos.ne' (a := c - δ) (b := c + δ)
    change (∫ t in (c - δ)..(c + δ), Real.exp (s * packet (L n - m) ((2 : ℝ) ^ m * t))) = _
    rw [hcomp, smul_eq_mul]
    have hmul : (2 : ℝ) ^ m * δ = 1 := by
      dsimp [δ]
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have hl : (2 : ℝ) ^ m * (c - δ) = (2 : ℝ) ^ m * c - 1 := by rw [mul_sub, hmul]
    have hr' : (2 : ℝ) ^ m * (c + δ) = (2 : ℝ) ^ m * c + 1 := by rw [mul_add, hmul]
    rw [hl, hr']
    have hper : Function.Periodic (fun w => Real.exp (s * packet (L n - m) w)) 1 :=
      fun w => congrArg (fun u => Real.exp (s * u)) (periodic_packet (L n - m) w)
    have hcont : Continuous (fun w => Real.exp (s * packet (L n - m) w)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_packet (L n - m)))
    rw [periodic_integral_len2 _ hcont hper ((2 : ℝ) ^ m * c)]
    have hinv : ((2 : ℝ) ^ m)⁻¹ = δ := by dsimp [δ]; rw [inv_pow]
    rw [hinv]
    ring
  have hmom : (∫ w in (0 : ℝ)..1, Real.exp (s * packet (L n - m) w)) ≤
      Real.exp ((L n : ℝ) * s ^ 2 / 2) := by
    calc
      _ ≤ (Real.cosh s) ^ (L n - m) := exponentialMoment (L n - m) s
      _ ≤ (Real.exp (s ^ 2 / 2)) ^ (L n - m) := by
        gcongr
        exact Real.cosh_le_exp_half_sq s
      _ = Real.exp (((L n - m : ℕ) : ℝ) * (s ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((L n : ℝ) * s ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have hsubL : ((L n - m : ℕ) : ℝ) ≤ (L n : ℝ) := by exact_mod_cast Nat.sub_le (L n) m
        have : 0 ≤ s ^ 2 / 2 := by positivity
        nlinarith
  calc
    (∫ t in (c - δ)..(c + δ), (Aset n).indicator (fun _ => (1 : ℝ)) t)
        ≤ Real.exp (-s * ((L n : ℝ) / (4 * (r : ℝ)))) *
            (2 * δ * Real.exp ((L n : ℝ) * s ^ 2 / 2)) := by
          rw [hsub] at hstep1
          exact hstep1.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmom (by positivity)) (Real.exp_pos _).le)
    _ = 2 * δ * Real.exp (-s * ((L n : ℝ) / (4 * (r : ℝ))) + (L n : ℝ) * s ^ 2 / 2) := by
          rw [Real.exp_add]; ring
    _ = 2 * δ * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by
          congr 2
          dsimp [s]
          field_simp [hrpos.ne']
          ring

lemma integral_indicator_inter_Icc_le {S : Set ℝ} (hS : MeasurableSet S) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in (0 : ℝ)..1, (S ∩ Set.Icc a b).indicator (fun _ => (1 : ℝ)) t) ≤
      ∫ t in a..b, S.indicator (fun _ => (1 : ℝ)) t := by
  have hiS (u v : ℝ) : IntervalIntegrable (S.indicator (fun _ => (1 : ℝ))) volume u v :=
    intervalIntegrable_indicator_of_continuous continuous_const hS
  have hiSI (u v : ℝ) : IntervalIntegrable ((S ∩ Set.Icc a b).indicator (fun _ => (1 : ℝ))) volume u v :=
    intervalIntegrable_indicator_of_continuous continuous_const (hS.inter measurableSet_Icc)
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab]
  have heq : (∫ t in Set.Ioc (0 : ℝ) 1, (S ∩ Set.Icc a b).indicator (fun _ => (1 : ℝ)) t) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (Set.Ioc a b).indicator (S.indicator (fun _ => (1 : ℝ))) t := by
    apply MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
    have ha_ae : ∀ᵐ t ∂volume, t ≠ a := by
      rw [ae_iff]
      simp
    filter_upwards [ha_ae] with t ht _
    by_cases hI : t ∈ Set.Ioc a b
    · have hIc : t ∈ Set.Icc a b := ⟨hI.1.le, hI.2⟩
      by_cases hSt : t ∈ S <;> simp [hI, hIc, hSt]
    · have hIc : t ∉ Set.Icc a b := by
        intro hmem
        exact hI ⟨lt_of_le_of_ne hmem.1 (Ne.symm ht), hmem.2⟩
      simp [hI, hIc]
  rw [heq, MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  have hnonneg : 0 ≤ᶠ[MeasureTheory.ae (volume.restrict (Set.Ioc a b))]
      (S.indicator (fun _ => (1 : ℝ))) := by
    filter_upwards with t
    by_cases ht : t ∈ S <;> simp [ht]
  exact MeasureTheory.setIntegral_mono_set (hiS a b).1 hnonneg
    (Filter.Eventually.of_forall fun _ ht => ht.2)

lemma sqrt_sqrt_lt_two_pow_half_L (n : ℕ) (hn : 4 ≤ n) :
    n.sqrt.sqrt < 2 * 2 ^ (L n / 2) := by
  have hlog_ge : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hL_eq : L n = Nat.log 2 n / 2 := by
    unfold L
    have : 1 ≤ Nat.log 2 n / 2 := by omega
    exact max_eq_right this
  have hpow : Nat.log 2 n + 1 ≤ 4 * (L n / 2 + 1) := by omega
  have hnlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h4 : n.sqrt.sqrt ^ 4 ≤ n := by
    have h1 : n.sqrt.sqrt ^ 2 ≤ n.sqrt := Nat.le_sqrt'.mp le_rfl
    have h2 : n.sqrt ^ 2 ≤ n := Nat.le_sqrt'.mp le_rfl
    calc
      n.sqrt.sqrt ^ 4 = (n.sqrt.sqrt ^ 2) ^ 2 := by ring
      _ ≤ n.sqrt ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ n := h2
  have hlt4 : n.sqrt.sqrt ^ 4 < (2 * 2 ^ (L n / 2)) ^ 4 := by
    calc
      n.sqrt.sqrt ^ 4 ≤ n := h4
      _ < 2 ^ (Nat.log 2 n + 1) := hnlt
      _ ≤ 2 ^ (4 * (L n / 2 + 1)) := Nat.pow_le_pow_right (by decide) hpow
      _ = (2 ^ (L n / 2 + 1)) ^ 4 := by rw [← pow_mul, mul_comm]
      _ = (2 * 2 ^ (L n / 2)) ^ 4 := by congr 1; exact pow_succ' 2 (L n / 2)
  by_contra hge
  push_neg at hge
  have := Nat.pow_le_pow_left hge 4
  omega

lemma shell_bound_Ik (n q k a b : ℕ) (hn : 4 ≤ n) (hq : 3 ≤ q) (hodd : Odd q) (hndvd : ¬ q ∣ k)
    (hqH : q ≤ n.sqrt.sqrt) (hab : a ≤ b) (hbH : 2 * b ≤ n.sqrt.sqrt)
    (hL : 56 * Nat.log 2 q ≤ L n) :
    let a' := (a + q - 1) / q
    let b' := b / q
    let c : ℝ := (k : ℝ) / (2 * (q : ℝ))
    let Ik : Set ℝ := Set.Icc (c - 1 / (4 * (q : ℝ))) (c + 1 / (4 * (q : ℝ)))
    (∫ t in (0 : ℝ)..1, (B n ∩ Ik).indicator
      (fun t => |∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|) t) ≤
      (2 * (L n : ℝ) + 16) / (q : ℝ) * Real.exp (-(L n : ℝ) / (32 * (Nat.log 2 q : ℝ) ^ 2)) := by
  intro a' b' c Ik
  let mMax := L n / 2
  let r := Nat.log 2 q
  let U : ℕ → Set ℝ := fun m => Set.Icc (c - (2 : ℝ)⁻¹ ^ m) (c + (2 : ℝ)⁻¹ ^ m)
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hHlt : n.sqrt.sqrt < 2 * 2 ^ mMax := sqrt_sqrt_lt_two_pow_half_L n hn
  have hNle : ((Finset.Icc a' b').card : ℝ) ≤ 4 * (2 : ℝ) ^ mMax / (q : ℝ) := by
    have hcard : (Finset.Icc a' b').card ≤ b / q + 1 := by
      rw [Nat.card_Icc]
      exact Nat.sub_le _ _
    have hbq : b / q ≤ n.sqrt.sqrt / q := Nat.div_le_div_right (by omega)
    have hle1 : ((Finset.Icc a' b').card : ℝ) ≤ (n.sqrt.sqrt : ℝ) / (q : ℝ) + 1 := by
      have h1 : (Finset.Icc a' b').card ≤ n.sqrt.sqrt / q + 1 := by omega
      have h2 : ((n.sqrt.sqrt / q : ℕ) : ℝ) ≤ (n.sqrt.sqrt : ℝ) / (q : ℝ) := Nat.cast_div_le
      have h3 : ((Finset.Icc a' b').card : ℝ) ≤ ((n.sqrt.sqrt / q : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hqHr : (q : ℝ) ≤ (n.sqrt.sqrt : ℝ) := by exact_mod_cast hqH
    have h1le : (1 : ℝ) ≤ (n.sqrt.sqrt : ℝ) / (q : ℝ) := (one_le_div hqp).mpr hqHr
    have hHltR : (n.sqrt.sqrt : ℝ) ≤ 2 * (2 : ℝ) ^ mMax := by exact_mod_cast hHlt.le
    calc
      ((Finset.Icc a' b').card : ℝ) ≤ 2 * ((n.sqrt.sqrt : ℝ) / (q : ℝ)) := by linarith
      _ ≤ 2 * ((2 * (2 : ℝ) ^ mMax) / (q : ℝ)) := by gcongr
      _ = 4 * (2 : ℝ) ^ mMax / (q : ℝ) := by ring
  let g : ℝ → ℝ := fun t =>
    |∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|
  let rhs : ℝ → ℝ := fun t =>
    (4 * (2 : ℝ) ^ mMax / (q : ℝ)) * (Aset n ∩ U mMax).indicator (fun _ => (1 : ℝ)) t +
    ∑ m ∈ Finset.range mMax,
      ((2 : ℝ) ^ m / (q : ℝ)) * (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (B n ∩ Ik).indicator g t ≤ rhs t := by
    intro t _
    have hnonneg_sum : ∀ m, 0 ≤ ((2 : ℝ) ^ m / (q : ℝ)) *
        (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t := by
      intro m
      apply mul_nonneg (by positivity)
      by_cases hm : t ∈ Aset n ∩ U m <;> simp [hm]
    have hnonneg_core : 0 ≤ (4 * (2 : ℝ) ^ mMax / (q : ℝ)) *
        (Aset n ∩ U mMax).indicator (fun _ => (1 : ℝ)) t := by
      apply mul_nonneg (by positivity)
      by_cases hm : t ∈ Aset n ∩ U mMax <;> simp [hm]
    by_cases ht : t ∈ B n ∩ Ik
    · rw [Set.indicator_of_mem ht]
      have hAt : t ∈ Aset n := ht.1.2
      have hIkt : |t - c| ≤ 1 / (4 * (q : ℝ)) := by
        rw [abs_le]
        constructor <;> linarith [ht.2.1, ht.2.2]
      by_cases hcore : |t - c| ≤ (2 : ℝ)⁻¹ ^ mMax
      · have hUt : t ∈ Aset n ∩ U mMax := by
          refine ⟨hAt, ?_⟩
          have := abs_le.mp hcore
          exact ⟨by linarith, by linarith⟩
        have hg : g t ≤ 4 * (2 : ℝ) ^ mMax / (q : ℝ) := by
          calc
            g t ≤ ∑ j ∈ Finset.Icc a' b',
                |Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.Icc a' b', (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
            _ = ((Finset.Icc a' b').card : ℝ) := by simp
            _ ≤ 4 * (2 : ℝ) ^ mMax / (q : ℝ) := hNle
        dsimp [rhs]
        rw [Set.indicator_of_mem hUt, mul_one]
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.range mMax,
            (2 : ℝ) ^ m / (q : ℝ) * (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t :=
          Finset.sum_nonneg fun m _ => hnonneg_sum m
        linarith
      · push_neg at hcore
        have hlt1 : |t - c| ≤ (2 : ℝ)⁻¹ ^ 0 := by
          rw [pow_zero]
          have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          have : (1 : ℝ) ≤ 4 * (q : ℝ) := by linarith
          exact hIkt.trans ((div_le_one (by positivity)).mpr this)
        have hexm : ∃ m < mMax, (2 : ℝ)⁻¹ ^ (m + 1) < |t - c| ∧ |t - c| ≤ (2 : ℝ)⁻¹ ^ m := by
          have hstep : ∀ N : ℕ, (2 : ℝ)⁻¹ ^ N < |t - c| → |t - c| ≤ (2 : ℝ)⁻¹ ^ 0 →
              ∃ m < N, (2 : ℝ)⁻¹ ^ (m + 1) < |t - c| ∧ |t - c| ≤ (2 : ℝ)⁻¹ ^ m := by
            intro N
            induction N with
            | zero => intro h1 h2; linarith
            | succ N ih =>
              intro h1 h2
              by_cases hmid : |t - c| ≤ (2 : ℝ)⁻¹ ^ N
              · exact ⟨N, Nat.lt_succ_self N, h1, hmid⟩
              · push_neg at hmid
                obtain ⟨m, hm, hm1, hm2⟩ := ih hmid h2
                exact ⟨m, Nat.lt_succ_of_lt hm, hm1, hm2⟩
          exact hstep mMax hcore hlt1
        obtain ⟨m, hmLt, hmLo, hmHi⟩ := hexm
        have hUt : t ∈ Aset n ∩ U m := by
          refine ⟨hAt, ?_⟩
          have := abs_le.mp hmHi
          exact ⟨by linarith, by linarith⟩
        have hg : g t ≤ (2 : ℝ) ^ m / (q : ℝ) := by
          by_cases hab' : a' ≤ b'
          · have h2q : |2 * (q : ℝ) * (t - c)| ≤ 1 / 2 := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ))]
              have := mul_le_mul_of_nonneg_left hIkt (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
              have hsimp : 2 * (q : ℝ) * (1 / (4 * (q : ℝ))) = 1 / 2 := by
                field_simp [hqp.ne']; ring
              linarith
            have hsin_eq : |Real.sin (Real.pi * (2 * (q : ℝ) * t))| =
                |Real.sin (Real.pi * (2 * (q : ℝ) * (t - c)))| := by
              have heq : Real.pi * (2 * (q : ℝ) * t) =
                  Real.pi * (2 * (q : ℝ) * (t - c)) + (k : ℝ) * Real.pi := by
                dsimp [c]
                field_simp [hqp.ne']
                ring
              rw [heq, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hsin_lb : 4 * (q : ℝ) * |t - c| ≤ |Real.sin (Real.pi * (2 * (q : ℝ) * t))| := by
              rw [hsin_eq]
              have hs := sin_pi_lower h2q
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ))] at hs
              linarith
            have htc_pos : 0 < |t - c| := lt_trans (by positivity) hmLo
            have hsin_ne : Real.sin (Real.pi * (2 * (q : ℝ) * t)) ≠ 0 := by
              intro h0
              rw [h0, abs_zero] at hsin_lb
              nlinarith
            have hg_eq : g t = |∑ j ∈ Finset.Icc a' b',
                Real.cos (2 * Real.pi * (j : ℝ) * (2 * (q : ℝ) * t))| := by
              dsimp only [g]
              apply congrArg abs
              apply Finset.sum_congr rfl
              intro j _
              apply congrArg Real.cos
              push_cast
              ring
            rw [hg_eq]
            calc
              _ ≤ ‖∑ j ∈ Finset.Icc a' b', E (2 * (q : ℝ) * t) ^ j‖ :=
                abs_cos_Icc_le_norm a' b' (2 * (q : ℝ) * t)
              _ ≤ 1 / |Real.sin (Real.pi * (2 * (q : ℝ) * t))| :=
                norm_geom_Icc_le_sin a' b' hab' (2 * (q : ℝ) * t) hsin_ne
              _ ≤ 1 / (4 * (q : ℝ) * |t - c|) :=
                one_div_le_one_div_of_le (by positivity) hsin_lb
              _ ≤ 1 / (4 * (q : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1)) :=
                one_div_le_one_div_of_le (by positivity) (by gcongr)
              _ = (2 : ℝ) ^ m / (2 * (q : ℝ)) := by
                rw [pow_succ, inv_pow]
                field_simp [hqp.ne']
                ring
              _ ≤ (2 : ℝ) ^ m / (q : ℝ) := by
                have : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
                rw [div_le_div_iff₀ (by positivity) hqp]
                nlinarith
          · have hE : Finset.Icc a' b' = ∅ := Finset.Icc_eq_empty hab'
            simp only [g, hE, Finset.sum_empty, abs_zero]
            positivity
        have hsingle : ((2 : ℝ) ^ m / (q : ℝ)) * (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t ≤
            ∑ i ∈ Finset.range mMax,
              ((2 : ℝ) ^ i / (q : ℝ)) * (Aset n ∩ U i).indicator (fun _ => (1 : ℝ)) t :=
          Finset.single_le_sum (fun i _ => hnonneg_sum i) (Finset.mem_range.mpr hmLt)
        rw [Set.indicator_of_mem hUt, mul_one] at hsingle
        dsimp [rhs]
        linarith
    · rw [Set.indicator_of_notMem ht]
      dsimp [rhs]
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range mMax,
          (2 : ℝ) ^ m / (q : ℝ) * (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t :=
        Finset.sum_nonneg fun m _ => hnonneg_sum m
      linarith
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hi_lhs : IntervalIntegrable ((B n ∩ Ik).indicator g) volume 0 1 :=
    intervalIntegrable_indicator_of_continuous hg_cont ((measurable_B n).inter measurableSet_Icc)
  have hi_term (m : ℕ) : IntervalIntegrable
      (fun t => ((2 : ℝ) ^ m / (q : ℝ)) * (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t) volume 0 1 :=
    (intervalIntegrable_indicator_one ((measurable_Aset n).inter measurableSet_Icc)).const_mul _
  have hi_core : IntervalIntegrable
      (fun t => (4 * (2 : ℝ) ^ mMax / (q : ℝ)) * (Aset n ∩ U mMax).indicator (fun _ => (1 : ℝ)) t)
      volume 0 1 :=
    (intervalIntegrable_indicator_one ((measurable_Aset n).inter measurableSet_Icc)).const_mul _
  have hi_rhs : IntervalIntegrable rhs volume 0 1 :=
    hi_core.add (intervalIntegrable_finset_sum (Finset.range mMax) _ (fun m _ => hi_term m))
  have hmeas_m (m : ℕ) (hm : m ≤ mMax) :
      (∫ t in (0 : ℝ)..1, (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t) ≤
        2 * (2 : ℝ)⁻¹ ^ m * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by
    have hδ : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
    exact (integral_indicator_inter_Icc_le (measurable_Aset n) (by linarith)).trans
      (local_Aset_measure n q k m hq hodd hndvd hm hL)
  calc
    (∫ t in (0 : ℝ)..1, (B n ∩ Ik).indicator g t) ≤ ∫ t in (0 : ℝ)..1, rhs t :=
      intervalIntegral.integral_mono_on zero_le_one hi_lhs hi_rhs hpt
    _ = (4 * (2 : ℝ) ^ mMax / (q : ℝ)) *
          (∫ t in (0 : ℝ)..1, (Aset n ∩ U mMax).indicator (fun _ => (1 : ℝ)) t) +
        ∑ m ∈ Finset.range mMax, ((2 : ℝ) ^ m / (q : ℝ)) *
          (∫ t in (0 : ℝ)..1, (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t) := by
          dsimp only [rhs]
          rw [intervalIntegral.integral_add hi_core
            (intervalIntegrable_finset_sum (Finset.range mMax) _ (fun m _ => hi_term m)),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finsetSum (fun m _ => hi_term m)]
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          exact intervalIntegral.integral_const_mul _ _
    _ ≤ (4 * (2 : ℝ) ^ mMax / (q : ℝ)) *
          (2 * (2 : ℝ)⁻¹ ^ mMax * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2))) +
        ∑ m ∈ Finset.range mMax, ((2 : ℝ) ^ m / (q : ℝ)) *
          (2 * (2 : ℝ)⁻¹ ^ m * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (hmeas_m mMax le_rfl) (by positivity)
          · apply Finset.sum_le_sum
            intro m hm
            exact mul_le_mul_of_nonneg_left (hmeas_m m (le_of_lt (Finset.mem_range.mp hm)))
              (by positivity)
    _ = (8 / (q : ℝ) + (mMax : ℝ) * (2 / (q : ℝ))) *
          Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by
          have hcancel (m : ℕ) : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
          have h1 : (4 * (2 : ℝ) ^ mMax / (q : ℝ)) *
              (2 * (2 : ℝ)⁻¹ ^ mMax * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2))) =
              (8 / (q : ℝ)) * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by
            calc
              _ = 8 * ((2 : ℝ) ^ mMax * (2 : ℝ)⁻¹ ^ mMax) / (q : ℝ) *
                  Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by ring
              _ = _ := by rw [hcancel, mul_one]
          have h2 : (∑ m ∈ Finset.range mMax, ((2 : ℝ) ^ m / (q : ℝ)) *
              (2 * (2 : ℝ)⁻¹ ^ m * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)))) =
              (mMax : ℝ) * (2 / (q : ℝ)) * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by
            have hterm_eq (m : ℕ) : ((2 : ℝ) ^ m / (q : ℝ)) *
                (2 * (2 : ℝ)⁻¹ ^ m * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2))) =
                (2 / (q : ℝ)) * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by
              calc
                _ = 2 * ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) / (q : ℝ) *
                    Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by ring
                _ = _ := by rw [hcancel, mul_one]
            simp_rw [hterm_eq]
            simp [mul_assoc]
          rw [h1, h2]
          ring
    _ ≤ (2 * (L n : ℝ) + 16) / (q : ℝ) * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have hmL : (mMax : ℝ) ≤ (L n : ℝ) := by exact_mod_cast Nat.div_le_self (L n) 2
          rw [show 8 / (q : ℝ) + (mMax : ℝ) * (2 / (q : ℝ)) = (2 * (mMax : ℝ) + 8) / (q : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) hqp.le

lemma block_integral_regime1 (n q a b : ℕ) (hn : 4 ≤ n) (hq : 3 ≤ q) (hodd : Odd q)
    (hqH : q ≤ n.sqrt.sqrt) (hab : a ≤ b) (hbH : 2 * b ≤ n.sqrt.sqrt)
    (hL : 56 * Nat.log 2 q ≤ L n) :
    |∫ t in (0 : ℝ)..1, (B n).indicator (FJ a b q) t| ≤
      (4 * (L n : ℝ) + 42) * Real.exp (-(L n : ℝ) / (32 * (Nat.log 2 q : ℝ) ^ 2)) := by
  let a' := (a + q - 1) / q
  let b' := b / q
  let N := (Finset.Icc a' b').card
  let M := (Finset.Icc a b).card
  let r := Nat.log 2 q
  have hr : 1 ≤ r := Nat.le_log_of_pow_le (by decide) (by omega)
  have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let near : Set ℝ := {t : ℝ | ∃ m : ℤ, |2 * t - (m : ℝ)| ≤ 1 / (2 * (q : ℝ))}
  let Kset : Finset ℕ := (Finset.Icc 1 (2 * q - 1)).erase q
  let Ik : ℕ → Set ℝ := fun k =>
    Set.Icc ((k : ℝ) / (2 * (q : ℝ)) - 1 / (4 * (q : ℝ)))
      ((k : ℝ) / (2 * (q : ℝ)) + 1 / (4 * (q : ℝ)))
  let g1 : ℝ → ℝ := fun t =>
    |∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|
  let rhs : ℝ → ℝ := fun t =>
    (10 : ℝ) * (B n).indicator (fun _ => (1 : ℝ)) t +
    ∑ k ∈ Kset, (B n ∩ Ik k).indicator g1 t
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(B n).indicator (FJ a b q) t| ≤ rhs t := by
    intro t ht
    have hsum_nonneg : 0 ≤ ∑ k ∈ Kset, (B n ∩ Ik k).indicator g1 t := by
      apply Finset.sum_nonneg
      intro k _
      by_cases hk : t ∈ B n ∩ Ik k
      · rw [Set.indicator_of_mem hk]; exact abs_nonneg _
      · rw [Set.indicator_of_notMem hk]
    by_cases hBt : t ∈ B n
    · rw [Set.indicator_of_mem hBt]
      by_cases hnear : t ∈ near
      · have hFJ := near_zero_half_bound a b q hab (by omega) t hnear
        have hpi : 2 * Real.pi + 1 ≤ 10 := by linarith [Real.pi_lt_d2]
        dsimp [rhs]
        rw [Set.indicator_of_mem hBt, mul_one]
        linarith
      · have hfar : ∀ m : ℤ, 1 / (2 * (q : ℝ)) < |2 * t - (m : ℝ)| := by
          intro m
          by_contra hle
          exact hnear ⟨m, not_lt.mp hle⟩
        have h2 := far_second_term_bound a b q hab (by omega) t hfar
        have hFJ_tri : |FJ a b q t| ≤ g1 t + 2 := by
          have htri := abs_sub
            (∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t))
            (((N : ℝ) / (M : ℝ)) *
              (∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t)))
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / (M : ℝ))] at htri
          exact htri.trans (by linarith)
        let k0 : ℕ := ⌊2 * (q : ℝ) * t + 1 / 2⌋₊
        have hk0_nonneg : 0 ≤ 2 * (q : ℝ) * t + 1 / 2 := by nlinarith [ht.1]
        have hk0_le : (k0 : ℝ) ≤ 2 * (q : ℝ) * t + 1 / 2 := Nat.floor_le hk0_nonneg
        have hk0_gt : 2 * (q : ℝ) * t + 1 / 2 < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
        have hk0_Ikt : t ∈ Ik k0 := by
          have habs : |2 * (q : ℝ) * t - (k0 : ℝ)| ≤ 1 / 2 := by
            rw [abs_le]; constructor <;> linarith
          have hdiv : |t - (k0 : ℝ) / (2 * (q : ℝ))| ≤ 1 / (4 * (q : ℝ)) := by
            have heq : 2 * (q : ℝ) * t - (k0 : ℝ) =
                2 * (q : ℝ) * (t - (k0 : ℝ) / (2 * (q : ℝ))) := by
              field_simp [hqp.ne']
            rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ))] at habs
            rw [le_div_iff₀ (by positivity)]
            linarith
          have := abs_le.mp hdiv
          exact ⟨by linarith, by linarith⟩
        have hk0_le2q : k0 ≤ 2 * q := by
          have : (k0 : ℝ) < (2 * q + 1 : ℕ) := by
            push_cast
            nlinarith [ht.2]
          have : k0 < 2 * q + 1 := by exact_mod_cast this
          omega
        have hk0_ne0 : k0 ≠ 0 := by
          intro h0
          have hdist := hfar 0
          simp only [Int.cast_zero, sub_zero] at hdist
          have h1 : |t - 0| ≤ 1 / (4 * (q : ℝ)) := by
            have := hk0_Ikt
            dsimp [Ik] at this
            rw [h0] at this
            simp only [Nat.cast_zero, zero_div, zero_sub, zero_add] at this
            rw [abs_le]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
          rw [sub_zero] at h1
          have : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [this] at hdist
          have : 2 * (1 / (4 * (q : ℝ))) = 1 / (2 * (q : ℝ)) := by ring
          linarith
        have hk0_neq : k0 ≠ q := by
          intro hqeq
          have hdist := hfar 1
          simp only [Int.cast_one] at hdist
          have h1 : |t - 1 / 2| ≤ 1 / (4 * (q : ℝ)) := by
            have := hk0_Ikt
            dsimp [Ik] at this
            rw [hqeq] at this
            have hhalf : (q : ℝ) / (2 * (q : ℝ)) = 1 / 2 := by field_simp [hqp.ne']
            rw [hhalf] at this
            rw [abs_le]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
          have : |2 * t - 1| = 2 * |t - 1 / 2| := by
            rw [show 2 * t - 1 = 2 * (t - 1 / 2) by ring, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [this] at hdist
          have : 2 * (1 / (4 * (q : ℝ))) = 1 / (2 * (q : ℝ)) := by ring
          linarith
        have hk0_ne2q : k0 ≠ 2 * q := by
          intro h2q
          have hdist := hfar 2
          simp only [Int.cast_ofNat] at hdist
          have h1 : |t - 1| ≤ 1 / (4 * (q : ℝ)) := by
            have := hk0_Ikt
            dsimp [Ik] at this
            rw [h2q] at this
            have hone : ((2 * q : ℕ) : ℝ) / (2 * (q : ℝ)) = 1 := by
              push_cast; field_simp [hqp.ne']
            rw [hone] at this
            rw [abs_le]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
          have : |2 * t - 2| = 2 * |t - 1| := by
            rw [show 2 * t - 2 = 2 * (t - 1) by ring, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [this] at hdist
          have : 2 * (1 / (4 * (q : ℝ))) = 1 / (2 * (q : ℝ)) := by ring
          linarith
        have hk0_mem : k0 ∈ Kset := by
          dsimp [Kset]
          exact Finset.mem_erase.mpr ⟨hk0_neq, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hsingle : g1 t ≤ ∑ k ∈ Kset, (B n ∩ Ik k).indicator g1 t := by
          have hterm := Finset.single_le_sum (f := fun k => (B n ∩ Ik k).indicator g1 t)
            (fun k _ => by
              by_cases hk : t ∈ B n ∩ Ik k
              · rw [Set.indicator_of_mem hk]; exact abs_nonneg _
              · rw [Set.indicator_of_notMem hk])
            hk0_mem
          have hmem : t ∈ B n ∩ Ik k0 := ⟨hBt, hk0_Ikt⟩
          rwa [Set.indicator_of_mem hmem] at hterm
        dsimp [rhs]
        rw [Set.indicator_of_mem hBt, mul_one]
        linarith
    · rw [Set.indicator_of_notMem hBt, abs_zero]
      dsimp [rhs]
      rw [Set.indicator_of_notMem hBt, mul_zero, zero_add]
      exact hsum_nonneg
  have hg1_cont : Continuous g1 := by dsimp [g1]; fun_prop
  have hi_lhs : IntervalIntegrable (fun t => |(B n).indicator (FJ a b q) t|) volume 0 1 :=
    (intervalIntegrable_indicator_of_continuous (continuous_FJ a b q) (measurable_B n)).abs
  have hi_B : IntervalIntegrable (fun t => (10 : ℝ) * (B n).indicator (fun _ => (1 : ℝ)) t) volume 0 1 :=
    (intervalIntegrable_indicator_one (measurable_B n)).const_mul 10
  have hi_k (k : ℕ) : IntervalIntegrable ((B n ∩ Ik k).indicator g1) volume 0 1 :=
    intervalIntegrable_indicator_of_continuous hg1_cont ((measurable_B n).inter measurableSet_Icc)
  have hi_rhs : IntervalIntegrable rhs volume 0 1 :=
    hi_B.add (intervalIntegrable_finset_sum Kset _ (fun k _ => hi_k k))
  have hexp_le : Real.exp (-(L n : ℝ) / 8) ≤ Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hLnn : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
    have h32 : (8 : ℝ) ≤ 32 * (r : ℝ) ^ 2 := by nlinarith
    have hdiv : (L n : ℝ) / (32 * (r : ℝ) ^ 2) ≤ (L n : ℝ) / 8 :=
      div_le_div_of_nonneg_left hLnn (by norm_num) h32
    rw [neg_div, neg_div]
    linarith
  have hKcard : (Kset.card : ℝ) ≤ 2 * (q : ℝ) := by
    have h1 : Kset.card ≤ 2 * q := by
      calc
        Kset.card ≤ (Finset.Icc 1 (2 * q - 1)).card := Finset.card_erase_le
        _ = 2 * q - 1 := by simp
        _ ≤ 2 * q := Nat.sub_le _ _
    exact_mod_cast h1
  calc
    |∫ t in (0 : ℝ)..1, (B n).indicator (FJ a b q) t|
        ≤ ∫ t in (0 : ℝ)..1, |(B n).indicator (FJ a b q) t| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, rhs t :=
          intervalIntegral.integral_mono_on zero_le_one hi_lhs hi_rhs hpt
    _ = 10 * (∫ t in (0 : ℝ)..1, (B n).indicator (fun _ => (1 : ℝ)) t) +
        ∑ k ∈ Kset, ∫ t in (0 : ℝ)..1, (B n ∩ Ik k).indicator g1 t := by
          dsimp only [rhs]
          rw [intervalIntegral.integral_add hi_B
            (intervalIntegrable_finset_sum Kset _ (fun k _ => hi_k k)),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finsetSum (fun k _ => hi_k k)]
    _ ≤ 10 * Real.exp (-(L n : ℝ) / 8) +
        ∑ _k ∈ Kset, (2 * (L n : ℝ) + 16) / (q : ℝ) *
          Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (area_B_le n) (by norm_num)
          · apply Finset.sum_le_sum
            intro k hk
            have hk_ne : k ≠ q := (Finset.mem_erase.mp hk).1
            have hk_Icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
            have hndvd : ¬ q ∣ k := by
              rintro ⟨c, rfl⟩
              have hc1 : 1 ≤ c := by
                by_contra hc0
                have : c = 0 := by omega
                subst this; omega
              have hqlt : q * c < 2 * q := by omega
              have hc2 : c < 2 := by nlinarith
              have : c = 1 := by omega
              subst this; exact hk_ne (mul_one q)
            exact shell_bound_Ik n q k a b hn hq hodd hndvd hqH hab hbH hL
    _ ≤ 10 * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) +
        (2 * (q : ℝ)) * ((2 * (L n : ℝ) + 16) / (q : ℝ) *
          Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
          · rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hKcard (by positivity)
    _ = (4 * (L n : ℝ) + 42) * Real.exp (-(L n : ℝ) / (32 * (r : ℝ) ^ 2)) := by
          field_simp [hqp.ne']
          ring

/-! ### Section 6: Dirichlet L1 bound, dyadic block sum for T, and Rankin tail bound -/

lemma dirichlet_L1_unit (M : ℕ) (hM : 1 ≤ M) :
    (∫ u in (0 : ℝ)..1, ‖∑ j ∈ Finset.range M, E u ^ j‖) ≤ 1 + Real.log (M : ℝ) := by
  let g : ℝ → ℝ := fun u => ‖∑ j ∈ Finset.range M, E u ^ j‖
  have hg_cont : Continuous g := by
    dsimp [g, E]
    fun_prop
  by_cases hM1 : M = 1
  · subst hM1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, norm_one, Nat.cast_one,
      Real.log_one, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      le_refl]
  · have hM2 : 2 ≤ M := by omega
    have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    let δ : ℝ := 1 / (2 * (M : ℝ))
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt : δ < 1 / 2 := by
      dsimp [δ]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsplit : (∫ u in (0 : ℝ)..1, g u) =
        (∫ u in (0 : ℝ)..δ, g u) +
        (∫ u in δ..(1 / 2 : ℝ), g u) +
        (∫ u in (1 / 2 : ℝ)..(1 - δ), g u) +
        (∫ u in (1 - δ)..1, g u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable ..) (hg_cont.intervalIntegrable ..),
          intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable ..) (hg_cont.intervalIntegrable ..),
          intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable ..) (hg_cont.intervalIntegrable ..)]
    have hg_le_M (u : ℝ) : g u ≤ (M : ℝ) := by
      dsimp [g]
      calc
        _ ≤ ∑ j ∈ Finset.range M, ‖E u ^ j‖ := norm_sum_le _ _
        _ = (M : ℝ) := by simp [norm_pow, norm_E]
    have hpart1 : (∫ u in (0 : ℝ)..δ, g u) ≤ 1 / 2 := by
      calc
        (∫ u in (0 : ℝ)..δ, g u) ≤ ∫ _u in (0 : ℝ)..δ, (M : ℝ) :=
          intervalIntegral.integral_mono_on hδpos.le (hg_cont.intervalIntegrable ..)
            intervalIntegrable_const (fun u _ => hg_le_M u)
        _ = δ * (M : ℝ) := by simp
        _ = 1 / 2 := by dsimp [δ]; field_simp [show (M : ℝ) ≠ 0 by linarith]
    have hpart4 : (∫ u in (1 - δ)..1, g u) ≤ 1 / 2 := by
      calc
        (∫ u in (1 - δ)..1, g u) ≤ ∫ _u in (1 - δ)..1, (M : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable ..)
            intervalIntegrable_const (fun u _ => hg_le_M u)
        _ = δ * (M : ℝ) := by simp [sub_sub_cancel]
        _ = 1 / 2 := by dsimp [δ]; field_simp [show (M : ℝ) ≠ 0 by linarith]
    have hg_eq_Icc (u : ℝ) : g u = ‖∑ j ∈ Finset.Icc 0 (M - 1), E u ^ j‖ := by
      dsimp [g]
      have hset : Finset.range M = Finset.Icc 0 (M - 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega
      rw [hset]
    have hpart2 : (∫ u in δ..(1 / 2 : ℝ), g u) ≤ Real.log (M : ℝ) / 2 := by
      have hint_inv : IntervalIntegrable (fun u : ℝ => 1 / (2 * u)) volume δ (1 / 2) := by
        have hcont : ContinuousOn (fun u : ℝ => 1 / (2 * u)) (Set.uIcc δ (1 / 2)) := by
          refine continuousOn_const.div (continuous_const.mul continuous_id).continuousOn ?_
          intro u hu
          rw [Set.uIcc_of_le hδ_lt.le] at hu
          exact (by linarith [hu.1] : (0 : ℝ) < 2 * u).ne'
        exact hcont.intervalIntegrable
      have hmono : (∫ u in δ..(1 / 2 : ℝ), g u) ≤ ∫ u in δ..(1 / 2 : ℝ), 1 / (2 * u) := by
        apply intervalIntegral.integral_mono_on hδ_lt.le (hg_cont.intervalIntegrable ..) hint_inv
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hδpos hu.1
        have hsin_lb : 2 * u ≤ |Real.sin (Real.pi * u)| := by
          have := sin_pi_lower (show |u| ≤ 1 / 2 by rw [abs_of_pos hu_pos]; exact hu.2)
          rwa [abs_of_pos hu_pos] at this
        have hsin_ne : Real.sin (Real.pi * u) ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hsin_lb; linarith
        rw [hg_eq_Icc]
        exact (norm_geom_Icc_le_sin 0 (M - 1) (Nat.zero_le _) u hsin_ne).trans
          (one_div_le_one_div_of_le (by positivity) hsin_lb)
      have heval : (∫ u in δ..(1 / 2 : ℝ), 1 / (2 * u)) = Real.log (M : ℝ) / 2 := by
        have h1 : (∫ u in δ..(1 / 2 : ℝ), 1 / (2 * u)) =
            (1 / 2 : ℝ) * ∫ u in δ..(1 / 2 : ℝ), u⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro u _
          ring
        rw [h1, integral_inv_of_pos hδpos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hdiv : (1 / 2 : ℝ) / δ = (M : ℝ) := by
          dsimp [δ]; field_simp [show (M : ℝ) ≠ 0 by linarith]
        rw [hdiv]
        ring
      linarith
    have hpart3 : (∫ u in (1 / 2 : ℝ)..(1 - δ), g u) ≤ Real.log (M : ℝ) / 2 := by
      have hint_inv : IntervalIntegrable (fun u : ℝ => 1 / (2 * (1 - u))) volume (1 / 2) (1 - δ) := by
        have hcont : ContinuousOn (fun u : ℝ => 1 / (2 * (1 - u))) (Set.uIcc (1 / 2) (1 - δ)) := by
          refine continuousOn_const.div
            (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn ?_
          intro u hu
          rw [Set.uIcc_of_le (by linarith)] at hu
          exact (by linarith [hu.2] : (0 : ℝ) < 2 * (1 - u)).ne'
        exact hcont.intervalIntegrable
      have hmono : (∫ u in (1 / 2 : ℝ)..(1 - δ), g u) ≤
          ∫ u in (1 / 2 : ℝ)..(1 - δ), 1 / (2 * (1 - u)) := by
        apply intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable ..) hint_inv
        intro u hu
        have hv_pos : 0 < 1 - u := by linarith [hu.2]
        have hsin_eq : |Real.sin (Real.pi * u)| = |Real.sin (Real.pi * (1 - u))| := by
          rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.sin_pi_sub]
        have hsin_lb : 2 * (1 - u) ≤ |Real.sin (Real.pi * u)| := by
          rw [hsin_eq]
          have := sin_pi_lower (show |1 - u| ≤ 1 / 2 by rw [abs_of_pos hv_pos]; linarith [hu.1])
          rwa [abs_of_pos hv_pos] at this
        have hsin_ne : Real.sin (Real.pi * u) ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hsin_lb; linarith
        rw [hg_eq_Icc]
        exact (norm_geom_Icc_le_sin 0 (M - 1) (Nat.zero_le _) u hsin_ne).trans
          (one_div_le_one_div_of_le (by positivity) hsin_lb)
      have heval : (∫ u in (1 / 2 : ℝ)..(1 - δ), 1 / (2 * (1 - u))) = Real.log (M : ℝ) / 2 := by
        have hcomp := intervalIntegral.integral_comp_sub_left (fun v : ℝ => 1 / (2 * v)) 1
          (a := (1 / 2 : ℝ)) (b := 1 - δ)
        rw [show (1 : ℝ) - (1 - δ) = δ by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hcomp
        rw [hcomp]
        have h1 : (∫ v in δ..(1 / 2 : ℝ), 1 / (2 * v)) =
            (1 / 2 : ℝ) * ∫ v in δ..(1 / 2 : ℝ), v⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro v _
          ring
        rw [h1, integral_inv_of_pos hδpos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hdiv : (1 / 2 : ℝ) / δ = (M : ℝ) := by
          dsimp [δ]; field_simp [show (M : ℝ) ≠ 0 by linarith]
        rw [hdiv]
        ring
      linarith
    linarith

lemma dirichlet_L1 (r a b : ℕ) (hr : 1 ≤ r) (hab : a ≤ b) :
    (∫ t in (0 : ℝ)..1, |∑ j ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((r * j : ℕ) : ℝ) * t)|) ≤
      1 + Real.log ((b + 1 - a : ℕ) : ℝ) := by
  let M := b + 1 - a
  have hM1 : 1 ≤ M := by omega
  let g : ℝ → ℝ := fun u => ‖∑ j ∈ Finset.range M, E u ^ j‖
  have hg_cont : Continuous g := by dsimp [g, E]; fun_prop
  have hg_per : Function.Periodic g 1 := by
    intro u
    dsimp [g]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [E_add, show E 1 = 1 from by simpa using E_int 1, mul_one]
  have hpt (t : ℝ) :
      |∑ j ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((r * j : ℕ) : ℝ) * t)| ≤
        g ((r : ℝ) * t) := by
    have heq : (∑ j ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((r * j : ℕ) : ℝ) * t)) =
        ∑ j ∈ Finset.Icc a b, Real.cos (2 * Real.pi * (j : ℝ) * ((r : ℝ) * t)) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring
    rw [heq]
    apply (abs_cos_Icc_le_norm a b ((r : ℝ) * t)).trans
    have hshift : (∑ j ∈ Finset.Icc a b, E ((r : ℝ) * t) ^ j) =
        E ((r : ℝ) * t) ^ a * ∑ i ∈ Finset.range M, E ((r : ℝ) * t) ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_nbij' (fun j => j - a) (fun i => a + i)
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
      · intro i hi; exact Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega)
      · intro j hj; have := Finset.mem_Icc.mp hj; omega
      · intro i _; omega
      · intro j hj
        have hja : a ≤ j := (Finset.mem_Icc.mp hj).1
        rw [← pow_add, Nat.add_sub_of_le hja]
    rw [hshift, norm_mul, norm_pow, norm_E, one_pow, one_mul]
  have hf_cont : Continuous (fun t =>
      |∑ j ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((r * j : ℕ) : ℝ) * t)|) := by
    fun_prop
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, g ((r : ℝ) * t) :=
      intervalIntegral.integral_mono_on zero_le_one (hf_cont.intervalIntegrable ..)
        ((hg_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable ..)
        (fun t _ => hpt t)
    _ = (r : ℝ)⁻¹ * ∫ u in (0 : ℝ)..(r : ℝ), g u := by
      simpa only [mul_zero, mul_one, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_left g hrpos.ne' (a := (0 : ℝ)) (b := 1)
    _ = ∫ u in (0 : ℝ)..1, g u := by
      rw [periodic_integral_nat g hg_cont hg_per r, ← mul_assoc, inv_mul_cancel₀ hrpos.ne', one_mul]
    _ ≤ 1 + Real.log (M : ℝ) := dirichlet_L1_unit M hM1

lemma block_integral_universal (n q a b : ℕ) (hq : 1 ≤ q) (hab : a ≤ b) (hb : b < 2 ^ L n) :
    |∫ t in (0 : ℝ)..1, (B n).indicator (FJ a b q) t| ≤ 2 * (1 + (L n : ℝ)) := by
  let a' := (a + q - 1) / q
  let b' := b / q
  let N := (Finset.Icc a' b').card
  let M := (Finset.Icc a b).card
  have hNM : (N : ℝ) / (M : ℝ) ≤ 1 := by
    have hMpos : 0 < M := by dsimp [M]; rw [Nat.card_Icc]; omega
    have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    rw [div_le_one hMr]
    have hle : N ≤ M := by
      dsimp [N, M]
      rw [Nat.card_Icc, Nat.card_Icc]
      by_cases h : a' ≤ b'
      · have h1 : q * a' ≤ a + q - 1 := Nat.mul_div_le (a + q - 1) q
        have h2 : q * b' ≤ b := Nat.mul_div_le b q
        have h3 : a ≤ q * a' := by
          dsimp only [a']
          have := Nat.div_add_mod (a + q - 1) q
          have := Nat.mod_lt (a + q - 1) (by omega : 0 < q)
          omega
        have : q * (b' - a') ≤ b - a := by
          rw [Nat.mul_sub_left_distrib]
          omega
        have : b' - a' ≤ b - a := le_trans (Nat.le_mul_of_pos_left _ (by omega)) this
        omega
      · omega
    exact_mod_cast hle
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogM : Real.log (M : ℝ) ≤ (L n : ℝ) := by
    have hMle : (M : ℝ) ≤ (2 : ℝ) ^ L n := by
      have : M ≤ 2 ^ L n := by dsimp [M]; rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hMpos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; rw [Nat.card_Icc]; exact_mod_cast (by omega : 0 < b + 1 - a)
    calc
      Real.log (M : ℝ) ≤ Real.log ((2 : ℝ) ^ L n) := Real.log_le_log hMpos hMle
      _ = (L n : ℝ) * Real.log 2 := Real.log_pow 2 (L n)
      _ ≤ (L n : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      _ = (L n : ℝ) := mul_one _
  let g1 : ℝ → ℝ := fun t =>
    |∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|
  let g2 : ℝ → ℝ := fun t =>
    |∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t)|
  have hg1_cont : Continuous g1 := by dsimp [g1]; fun_prop
  have hg2_cont : Continuous g2 := by dsimp [g2]; fun_prop
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(B n).indicator (FJ a b q) t| ≤ g1 t + g2 t := by
    intro t _
    by_cases hBt : t ∈ B n
    · rw [Set.indicator_of_mem hBt]
      have htri := abs_sub
        (∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t))
        (((N : ℝ) / (M : ℝ)) *
          (∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t)))
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / (M : ℝ))] at htri
      have h2 : ((N : ℝ) / (M : ℝ)) * g2 t ≤ g2 t := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hNM (abs_nonneg _)
      exact htri.trans (by linarith)
    · rw [Set.indicator_of_notMem hBt, abs_zero]
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hint1 : (∫ t in (0 : ℝ)..1, g1 t) ≤ 1 + (L n : ℝ) := by
    by_cases h : a' ≤ b'
    · have hNleM : N ≤ M := by
        have hMpos : (0 : ℝ) < (M : ℝ) := by
          dsimp [M]; rw [Nat.card_Icc]; exact_mod_cast (by omega : 0 < b + 1 - a)
        exact_mod_cast (div_le_one hMpos).mp hNM
      have hlogN : Real.log ((b' + 1 - a' : ℕ) : ℝ) ≤ (L n : ℝ) := by
        have hpos : (0 : ℝ) < ((b' + 1 - a' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b' + 1 - a')
        have hle : ((b' + 1 - a' : ℕ) : ℝ) ≤ (M : ℝ) := by
          have : b' + 1 - a' = N := (Nat.card_Icc a' b').symm
          exact_mod_cast (this ▸ hNleM)
        exact (Real.log_le_log hpos hle).trans hlogM
      exact (dirichlet_L1 (2 * q) a' b' (by omega) h).trans (by linarith)
    · have hE : Finset.Icc a' b' = ∅ := Finset.Icc_eq_empty h
      simp only [g1, hE, Finset.sum_empty, abs_zero, intervalIntegral.integral_zero]
      positivity
  have hint2 : (∫ t in (0 : ℝ)..1, g2 t) ≤ 1 + (L n : ℝ) := by
    have hMeq : b + 1 - a = M := (Nat.card_Icc a b).symm
    have hd := dirichlet_L1 2 a b (by decide) hab
    rw [hMeq] at hd
    linarith
  calc
    |∫ t in (0 : ℝ)..1, (B n).indicator (FJ a b q) t|
        ≤ ∫ t in (0 : ℝ)..1, |(B n).indicator (FJ a b q) t| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (g1 t + g2 t) :=
          intervalIntegral.integral_mono_on zero_le_one
            (intervalIntegrable_indicator_of_continuous (continuous_FJ a b q) (measurable_B n)).abs
            ((hg1_cont.add hg2_cont).intervalIntegrable ..) hpt
    _ = (∫ t in (0 : ℝ)..1, g1 t) + ∫ t in (0 : ℝ)..1, g2 t :=
          intervalIntegral.integral_add (hg1_cont.intervalIntegrable ..) (hg2_cont.intervalIntegrable ..)
    _ ≤ 2 * (1 + (L n : ℝ)) := by linarith

lemma dyadic_block_to_integral (n q k : ℕ) (hq : 1 ≤ q) :
    let J := (R n).filter (fun h => Nat.log 2 h = k)
    let lo := max (max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ) / 16)⌋₊) (2 ^ k)
    let hi := min n.sqrt.sqrt (2 ^ (k + 1) - 1)
    let a := (lo + 1) / 2
    let b := hi / 2
    (∑ h ∈ J.filter (fun h => (2 * q) ∣ h),
        (V n h - (∑ j ∈ J, V n j) / (J.card : ℝ))) =
      if a ≤ b then ∫ t in (0 : ℝ)..1, (B n).indicator (FJ a b q) t else 0 := by
  intro J lo hi a b
  have hJ_eq : J = (Finset.Icc a b).image (fun m => 2 * m) := by
    ext h
    simp only [J, R, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hlo, hhi⟩, hev⟩, hlog⟩
      have hpos : h ≠ 0 := by
        have : 1 ≤ max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ) / 16)⌋₊ :=
          (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left _ _)
        omega
      have hlogIff := (Nat.log_eq_iff (Or.inr ⟨by decide, hpos⟩)).mp hlog
      obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hev
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · dsimp [a, lo]; omega
      · dsimp [b, hi]; omega
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      have h2m_lo : lo ≤ 2 * m := by dsimp [a] at hm1; omega
      have h2m_hi : 2 * m ≤ hi := by dsimp [b] at hm2; omega
      have h1 : max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ) / 16)⌋₊ ≤ 2 * m :=
        (le_max_left _ _).trans h2m_lo
      have h2 : 2 * m ≤ n.sqrt.sqrt := h2m_hi.trans (min_le_left _ _)
      have h3 : 2 ^ k ≤ 2 * m := (le_max_right _ _).trans h2m_lo
      have h4 : 2 * m < 2 ^ (k + 1) := by
        have hle := h2m_hi.trans (min_le_right _ _)
        have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
        omega
      have hpos : 2 * m ≠ 0 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        omega
      exact ⟨⟨⟨h1, h2⟩, even_two_mul m⟩, (Nat.log_eq_iff (Or.inr ⟨by decide, hpos⟩)).mpr ⟨h3, h4⟩⟩
  let a' := (a + q - 1) / q
  let b' := b / q
  have hJq_eq : J.filter (fun h => (2 * q) ∣ h) =
      (Finset.Icc a' b').image (fun j => 2 * q * j) := by
    rw [hJ_eq]
    ext h
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨m, ⟨hm1, hm2⟩, rfl⟩, ⟨j, hj⟩⟩
      have hmq : m = q * j := by nlinarith
      subst hmq
      refine ⟨j, ⟨?_, ?_⟩, by ring⟩
      · dsimp [a']
        have hlt : a + q - 1 < q * (j + 1) := by
          have hmul : q * (j + 1) = q * j + q := by ring
          omega
        have hdiv : (a + q - 1) / q < j + 1 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by rw [mul_comm]; exact hlt)
        omega
      · dsimp [b']
        exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by nlinarith)
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      refine ⟨⟨q * j, ⟨?_, ?_⟩, by ring⟩, ⟨j, by ring⟩⟩
      · have h1 : a ≤ q * a' := by
          dsimp [a']
          have := Nat.div_add_mod (a + q - 1) q
          have := Nat.mod_lt (a + q - 1) (by omega : 0 < q)
          omega
        exact h1.trans (Nat.mul_le_mul_left q hj1)
      · exact (Nat.mul_le_mul_left q hj2).trans (Nat.mul_div_le b q)
  by_cases hab : a ≤ b
  · rw [ite_eq_left hab]
    have hinj2 : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by dsimp at h; omega
    have hinj2q : Function.Injective (fun j : ℕ => 2 * q * j) := fun _ _ h => by dsimp at h; nlinarith
    have hcardJ : J.card = (Finset.Icc a b).card := by
      rw [hJ_eq, Finset.card_image_of_injective _ hinj2]
    have hcardJq : (J.filter (fun h => (2 * q) ∣ h)).card = (Finset.Icc a' b').card := by
      rw [hJq_eq, Finset.card_image_of_injective _ hinj2q]
    have hsum1 : (∑ h ∈ J.filter (fun h => (2 * q) ∣ h), V n h) =
        ∫ t in (0 : ℝ)..1, (B n).indicator
          (fun t => ∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)) t := by
      rw [hJq_eq, Finset.sum_image (fun _ _ _ _ h => hinj2q h)]
      unfold V
      rw [← intervalIntegral.integral_finsetSum]
      · apply intervalIntegral.integral_congr
        intro t _
        by_cases ht : t ∈ B n <;> simp [ht]
      · intro j _
        exact intervalIntegrable_indicator_of_continuous (by fun_prop) (measurable_B n)
    have hsum2 : (∑ h ∈ J, V n h) =
        ∫ t in (0 : ℝ)..1, (B n).indicator
          (fun t => ∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t)) t := by
      rw [hJ_eq, Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
      unfold V
      rw [← intervalIntegral.integral_finsetSum]
      · apply intervalIntegral.integral_congr
        intro t _
        by_cases ht : t ∈ B n <;> simp [ht]
      · intro m _
        exact intervalIntegrable_indicator_of_continuous (by fun_prop) (measurable_B n)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardJq, hcardJ,
      hsum1, hsum2, ← mul_div_assoc, mul_comm ((Finset.Icc a' b').card : ℝ),
      mul_div_assoc, mul_comm _ (((Finset.Icc a' b').card : ℝ) / ((Finset.Icc a b).card : ℝ)),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro t _
      by_cases ht : t ∈ B n <;> simp [FJ, a', b', ht]
    · exact intervalIntegrable_indicator_of_continuous (by fun_prop) (measurable_B n)
    · exact (intervalIntegrable_indicator_of_continuous (by fun_prop) (measurable_B n)).const_mul _
  · rw [if_neg hab]
    have hEmpty : J = ∅ := by
      rw [hJ_eq, Finset.Icc_eq_empty hab, Finset.image_empty]
    simp [hEmpty]

lemma T_decompose_blocks (n d : ℕ) (hn : 4 ≤ n) :
    T n d = ∑ k ∈ Finset.range (L n + 1),
      let J := (R n).filter (fun h => Nat.log 2 h = k)
      ∑ h ∈ J.filter (fun h => d ∣ h),
        (V n h - (∑ j ∈ J, V n j) / (J.card : ℝ)) := by
  classical
  unfold T
  have hmaps : ∀ h ∈ (R n).filter (fun h => d ∣ h), Nat.log 2 h ∈ Finset.range (L n + 1) := by
    intro h hh
    have hhR := (Finset.mem_filter.mp hh).1
    have hle : h ≤ n.sqrt.sqrt := (Finset.mem_Icc.mp (Finset.mem_filter.mp hhR).1).2
    have hlt : n.sqrt.sqrt < 2 * 2 ^ (L n / 2) := sqrt_sqrt_lt_two_pow_half_L n hn
    have hlt2 : h < 2 ^ (L n + 1) := by
      have : 2 * 2 ^ (L n / 2) ≤ 2 ^ (L n + 1) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    by_cases h0 : h = 0
    · subst h0; simp
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_lt_succ
        (Nat.log_lt_of_lt_pow h0 hlt2)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k _
  have hfilt : ((R n).filter (fun h => d ∣ h)).filter (fun h => Nat.log 2 h = k) =
      ((R n).filter (fun h => Nat.log 2 h = k)).filter (fun h => d ∣ h) := by
    ext h; simp [and_left_comm, and_comm]
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro h hh
  have hlog : Nat.log 2 h = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2
  simp only [avgV, hlog]

lemma T_regime1_bound (n q : ℕ) (hn : 4 ≤ n) (hq : 3 ≤ q) (hodd : Odd q)
    (hqH : q ≤ n.sqrt.sqrt) (hL : 56 * Nat.log 2 q ≤ L n) :
    |T n (2 * q)| ≤
      ((L n : ℝ) + 1) * (4 * (L n : ℝ) + 42) *
        Real.exp (-(L n : ℝ) / (32 * (Nat.log 2 q : ℝ) ^ 2)) := by
  rw [T_decompose_blocks n (2 * q) hn]
  calc
    _ ≤ ∑ k ∈ Finset.range (L n + 1),
          |∑ h ∈ ((R n).filter (fun h => Nat.log 2 h = k)).filter (fun h => (2 * q) ∣ h),
            (V n h - (∑ j ∈ (R n).filter (fun h => Nat.log 2 h = k), V n j) /
              (((R n).filter (fun h => Nat.log 2 h = k)).card : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (L n + 1),
          (4 * (L n : ℝ) + 42) * Real.exp (-(L n : ℝ) / (32 * (Nat.log 2 q : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum
        intro k _
        rw [dyadic_block_to_integral n q k (by omega)]
        split_ifs with hab
        · have hbH : 2 * (min n.sqrt.sqrt (2 ^ (k + 1) - 1) / 2) ≤ n.sqrt.sqrt := by
            have := Nat.mul_div_le (min n.sqrt.sqrt (2 ^ (k + 1) - 1)) 2
            have := min_le_left n.sqrt.sqrt (2 ^ (k + 1) - 1)
            omega
          exact block_integral_regime1 n q _ _ hn hq hodd hqH hab hbH hL
        · rw [abs_zero]
          positivity
    _ = ((L n : ℝ) + 1) * (4 * (L n : ℝ) + 42) *
          Real.exp (-(L n : ℝ) / (32 * (Nat.log 2 q : ℝ) ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

lemma T_universal_bound (n q : ℕ) (hn : 4 ≤ n) (hq : 1 ≤ q) :
    |T n (2 * q)| ≤ 2 * ((L n : ℝ) + 1) ^ 2 := by
  rw [T_decompose_blocks n (2 * q) hn]
  have hHlt : n.sqrt.sqrt < 2 * 2 ^ (L n / 2) := sqrt_sqrt_lt_two_pow_half_L n hn
  have hL2 : 2 * 2 ^ (L n / 2) ≤ 2 ^ (L n + 1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ ∑ k ∈ Finset.range (L n + 1),
          |∑ h ∈ ((R n).filter (fun h => Nat.log 2 h = k)).filter (fun h => (2 * q) ∣ h),
            (V n h - (∑ j ∈ (R n).filter (fun h => Nat.log 2 h = k), V n j) /
              (((R n).filter (fun h => Nat.log 2 h = k)).card : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (L n + 1), 2 * (1 + (L n : ℝ)) := by
        apply Finset.sum_le_sum
        intro k _
        rw [dyadic_block_to_integral n q k hq]
        split_ifs with hab
        · have hb : min n.sqrt.sqrt (2 ^ (k + 1) - 1) / 2 < 2 ^ L n := by
            have h1 : min n.sqrt.sqrt (2 ^ (k + 1) - 1) ≤ n.sqrt.sqrt := min_le_left _ _
            have h2 : n.sqrt.sqrt < 2 * 2 ^ L n := by
              have : 2 ^ (L n / 2) ≤ 2 ^ L n := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 2)
              omega
            omega
          exact block_integral_universal n q _ _ hq hab hb
        · rw [abs_zero]
          positivity
    _ = 2 * ((L n : ℝ) + 1) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

lemma prod_coeffS_total (m : ℕ) (hm : 1 ≤ m) :
    (∑ S ∈ (primes7 m).powerset, coeffS S) ≤ (m : ℝ) := by
  have heq : (∑ S ∈ (primes7 m).powerset, coeffS S) =
      ∏ p ∈ primes7 m, (1 + (1 : ℝ) / ((p : ℝ) - 2)) := by
    rw [Finset.prod_one_add]
    rfl
  rw [heq]
  have h1 : (∏ p ∈ primes7 m, (1 + (1 : ℝ) / ((p : ℝ) - 2))) =
      ∏ p ∈ primes7 m, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
    ring
  rw [h1]
  let img := (primes7 m).image (fun p => p - 1)
  have hinj : ∀ a ∈ primes7 m, ∀ b ∈ primes7 m, a - 1 = b - 1 → a = b := by
    intro a ha b hb h
    have ha7 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hb7 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    omega
  have himg_eq : (∏ p ∈ primes7 m, ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      ∏ k ∈ img, (k : ℝ) / ((k : ℝ) - 1) := by
    rw [Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro p hp
    have hp7 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    ring
  rw [himg_eq]
  have hsub : img ⊆ Finset.Icc 2 m := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle : (∏ k ∈ img, (k : ℝ) / ((k : ℝ) - 1)) ≤
      ∏ k ∈ Finset.Icc 2 m, (k : ℝ) / ((k : ℝ) - 1) := by
    refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun k hk => ?_) (fun k hk _ => ?_)
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hsub hk)).1
      exact div_nonneg (by linarith) (by linarith)
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact (le_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) - 1)).mpr (by linarith)
  exact hle.trans (le_of_eq (tel m hm))

lemma prod_rpow_finset (S : Finset ℕ) (θ : ℝ) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ^ θ = ∏ p ∈ S, (p : ℝ) ^ θ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

lemma rankin_tail_bound (m b : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b) (hmb : m ≤ 2 ^ b) :
    (∑ S ∈ (primes7 m).powerset.filter (fun S => 2 ^ (10 * b ^ 2) < prodS S), coeffS S) ≤
      (m : ℝ) ^ 2 / (2 : ℝ) ^ (10 * b) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  let θ : ℝ := 1 / (b : ℝ)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hterm : ∀ S ∈ (primes7 m).powerset.filter (fun S => 2 ^ (10 * b ^ 2) < prodS S),
      (2 : ℝ) ^ (10 * b) * coeffS S ≤ ∏ p ∈ S, (2 : ℝ) / ((p : ℝ) - 2) := by
    intro S hS
    have hSsub : S ⊆ primes7 m := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hDlt : 2 ^ (10 * b ^ 2) < prodS S := (Finset.mem_filter.mp hS).2
    have hpow2 : (2 : ℝ) ^ (10 * b) ≤ (prodS S : ℝ) ^ θ := by
      have hcast : ((2 ^ (10 * b ^ 2) : ℕ) : ℝ) ≤ (prodS S : ℝ) := by exact_mod_cast hDlt.le
      have h1 : (((2 ^ (10 * b ^ 2) : ℕ) : ℝ)) ^ θ ≤ (prodS S : ℝ) ^ θ :=
        Real.rpow_le_rpow (by positivity) hcast hθ0
      have h2 : (((2 ^ (10 * b ^ 2) : ℕ) : ℝ)) ^ θ = (2 : ℝ) ^ (10 * b) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : ((10 * b ^ 2 : ℕ) : ℝ) * θ = ((10 * b : ℕ) : ℝ) := by
          dsimp [θ]
          push_cast
          field_simp [hbpos.ne']
        rw [hexp, Real.rpow_natCast]
      linarith
    have hprod_le : (prodS S : ℝ) ^ θ ≤ ∏ _p ∈ S, (2 : ℝ) := by
      unfold prodS
      rw [prod_rpow_finset]
      refine Finset.prod_le_prod₀ (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) θ) ?_
      intro p hp
      have hp_le : p ≤ 2 ^ b := le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (hSsub hp)).1).2 hmb
      have hcast : (p : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hp_le
      calc
        (p : ℝ) ^ θ ≤ ((2 : ℝ) ^ b) ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg p) hcast hθ0
        _ = (2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have : (b : ℝ) * θ = 1 := by dsimp [θ]; field_simp [hbpos.ne']
          rw [this, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_right (hpow2.trans hprod_le) (coeffS_nonneg m S hSsub)
    calc
      (2 : ℝ) ^ (10 * b) * coeffS S ≤ (∏ _p ∈ S, (2 : ℝ)) * coeffS S := hmul
      _ = ∏ p ∈ S, (2 : ℝ) / ((p : ℝ) - 2) := by
        unfold coeffS
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p _
        ring
  have hsum_le :
      (2 : ℝ) ^ (10 * b) *
        (∑ S ∈ (primes7 m).powerset.filter (fun S => 2 ^ (10 * b ^ 2) < prodS S), coeffS S) ≤
      (m : ℝ) ^ 2 := by
    calc
      _ = ∑ S ∈ (primes7 m).powerset.filter (fun S => 2 ^ (10 * b ^ 2) < prodS S),
            (2 : ℝ) ^ (10 * b) * coeffS S := by rw [Finset.mul_sum]
      _ ≤ ∑ S ∈ (primes7 m).powerset.filter (fun S => 2 ^ (10 * b ^ 2) < prodS S),
            ∏ p ∈ S, (2 : ℝ) / ((p : ℝ) - 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ S ∈ (primes7 m).powerset, ∏ p ∈ S, (2 : ℝ) / ((p : ℝ) - 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro S hS _
            apply Finset.prod_nonneg
            intro p hp
            have hp7 : (7 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).1).1
            exact div_nonneg (by norm_num) (by linarith)
      _ = ∏ p ∈ primes7 m, (1 + (2 : ℝ) / ((p : ℝ) - 2)) := (Finset.prod_one_add _).symm
      _ ≤ ∏ p ∈ primes7 m, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
            · have hp7 : (7 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
              positivity
            · have hp7 : (7 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              have hne : (p : ℝ) - 2 ≠ 0 := by linarith
              have heq : (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 - (1 + (2 : ℝ) / ((p : ℝ) - 2)) =
                  1 / ((p : ℝ) - 2) ^ 2 := by
                field_simp [hne]
                ring
              have hpos : (0 : ℝ) ≤ 1 / ((p : ℝ) - 2) ^ 2 := by positivity
              linarith
      _ = (∏ p ∈ primes7 m, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 := Finset.prod_pow _ _ _
      _ ≤ (m : ℝ) ^ 2 := by
            have hbase : ∏ p ∈ primes7 m, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (m : ℝ) := by
              have h1 : (∏ p ∈ primes7 m, (1 + (1 : ℝ) / ((p : ℝ) - 2))) =
                  ∏ p ∈ primes7 m, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
                apply Finset.prod_congr rfl
                intro p hp
                have hp7 : (7 : ℝ) ≤ (p : ℝ) := by
                  exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
                field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
                ring
              rw [← h1, Finset.prod_one_add]
              exact prod_coeffS_total m hm
            have hnn : 0 ≤ ∏ p ∈ primes7 m, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
              apply Finset.prod_nonneg
              intro p hp
              have hp7 : (7 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              exact div_nonneg (by linarith) (by linarith)
            exact pow_le_pow_left₀ hnn hbase 2
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (10 * b)), mul_comm]
  exact hsum_le

/-! ### Section 7: Threshold arithmetic and final assembly -/

lemma exp_growth_linear (m : ℕ) (hm : 40 ≤ m) : 4423680 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : 4423680 * (m + 1) ≤ 2 * (4423680 * m) := by omega
    calc
      4423680 * (m + 1) ≤ 2 * (4423680 * m) := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

lemma exp_growth_poly5 (b : ℕ) (hb : 45 ≤ b) :
    32 * (10 * b ^ 2 + 4) ^ 2 * (4 * b + 30) ≤ 2 ^ (b - 1) := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have hstep : 32 * (10 * (b + 1) ^ 2 + 4) ^ 2 * (4 * (b + 1) + 30) ≤
        2 * (32 * (10 * b ^ 2 + 4) ^ 2 * (4 * b + 30)) := by
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 45 := ⟨b - 45, by omega⟩
      have hdiff : (2 * (32 * (10 * (k + 45) ^ 2 + 4) ^ 2 * (4 * (k + 45) + 30)) : ℤ) -
          (32 * (10 * (k + 45 + 1) ^ 2 + 4) ^ 2 * (4 * (k + 45 + 1) + 30) : ℤ) ≥ 0 := by
        have hpos : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
        have heq : (2 * (32 * (10 * (k + 45) ^ 2 + 4) ^ 2 * (4 * (k + 45) + 30)) : ℤ) -
            (32 * (10 * (k + 45 + 1) ^ 2 + 4) ^ 2 * (4 * (k + 45 + 1) + 30) : ℤ) =
            12800 * (k : ℤ) ^ 5 + 2912000 * (k : ℤ) ^ 4 + 264458240 * (k : ℤ) ^ 3 +
            11984404480 * (k : ℤ) ^ 2 + 270995964928 * (k : ℤ) + 2446096287232 := by ring
        rw [heq]
        positivity
      exact_mod_cast Int.sub_nonneg.mp hdiff
    have hpow : 2 ^ ((b + 1) - 1) = 2 * 2 ^ (b - 1) := by
      have : (b + 1) - 1 = (b - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

lemma two_pow_le_exp_nat (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2e k
    _ = Real.exp ((k : ℝ) * 1) := (Real.exp_nat_mul 1 k).symm
    _ = Real.exp (k : ℝ) := by rw [mul_one]

private lemma exists_large_log (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, K ≤ Nat.log 2 n ∧ 4 ≤ n := by
  refine ⟨max 4 (2 ^ K), ?_⟩
  intro n hn
  refine ⟨?_, (le_max_left 4 (2 ^ K)).trans hn⟩
  exact Nat.le_log_of_pow_le (by decide) ((le_max_right 4 (2 ^ K)).trans hn)

theorem main_bound :
    ∃ N : ℕ, ∀ n ≥ N, Even n →
      2 * (∑ h ∈ R n, ((↑(n + 1 - h) : ℝ) * (M n h - W h)) * (V n h - avgV n h)) ≤
        (n : ℝ) / 147456 := by
  rcases exists_large_log (2 ^ 45) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn _
  obtain ⟨hlogn, hn4⟩ := hN n hn
  clear N hN hn
  have hL_ge : 2 ^ 44 ≤ L n := by
    have : 2 ^ 44 ≤ Nat.log 2 n / 2 := by
      have h2 : 2 ^ 45 = 2 * 2 ^ 44 := by rw [← pow_succ']
      omega
    exact this.trans (le_max_right _ _)
  have hL_eq : L n = Nat.log 2 n / 2 := by
    unfold L
    have : 1 ≤ Nat.log 2 n / 2 := by omega
    exact max_eq_right this
  have hL1 : 1 ≤ L n := le_max_left _ _
  let b := Nat.log 2 (L n) + 1
  have hb45 : 45 ≤ b := by
    have : 44 ≤ Nat.log 2 (L n) := Nat.le_log_of_pow_le (by decide) hL_ge
    omega
  have hL_lt_2b : L n < 2 ^ b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L n)
  have h2b1_le_L : 2 ^ (b - 1) ≤ L n := by
    have : b - 1 = Nat.log 2 (L n) := by omega
    rw [this]
    exact Nat.pow_log_le_self 2 (by omega)
  have hpoly5 : 32 * (10 * b ^ 2 + 4) ^ 2 * (4 * b + 30) ≤ L n :=
    (exp_growth_poly5 b hb45).trans h2b1_le_L
  -- Step 1: h-truncation bound
  have htrunc : |2 * ∑ h ∈ R n, (h : ℝ) * (M n h - W h) * (V n h - avgV n h)| ≤
      (n : ℝ) / 294912 := by
    have h1 := h_truncation_bound n
    have h2L_le_n : 2 ^ (2 * L n) ≤ n := by
      have : 2 * L n ≤ Nat.log 2 n := by rw [hL_eq]; omega
      exact (Nat.pow_le_pow_right (by decide) this).trans (Nat.pow_log_le_self 2 (by omega))
    have h2L_le_sqrt : 2 ^ (L n) ≤ n.sqrt := by
      refine Nat.le_sqrt'.mpr ?_
      rw [← pow_mul, mul_comm]
      exact h2L_le_n
    have hlin : 4423680 * L n ≤ n.sqrt :=
      (exp_growth_linear (L n) (by omega)).trans h2L_le_sqrt
    have hsq1 : n.sqrt.sqrt ^ 2 ≤ n.sqrt := Nat.le_sqrt'.mp le_rfl
    have hsq2 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
    have hnat : 4423680 * L n * n.sqrt.sqrt ^ 2 ≤ n := by
      calc
        4423680 * L n * n.sqrt.sqrt ^ 2 ≤ n.sqrt * n.sqrt := Nat.mul_le_mul hlin hsq1
        _ ≤ n := hsq2
    have hreal : (4423680 : ℝ) * (L n : ℝ) * ((n.sqrt.sqrt : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
      exact_mod_cast hnat
    have : 15 * (L n : ℝ) * ((n.sqrt.sqrt : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) / 294912 := by linarith
    exact h1.trans this
  -- Step 2: Uniform bound for Regime 1 and Regime 2
  let D := 2 ^ (10 * b ^ 2)
  have h15D_lt : 15 * D < 2 ^ (10 * b ^ 2 + 4) := by
    have hpow : 2 ^ (10 * b ^ 2 + 4) = 16 * 2 ^ (10 * b ^ 2) := by rw [pow_add]; ring
    dsimp [D]
    have hpos : 0 < 2 ^ (10 * b ^ 2) := by positivity
    omega
  have h15D_le_H : 15 * D ≤ n.sqrt.sqrt := by
    have hexp : 4 * (10 * b ^ 2 + 4) ≤ 2 * L n := by
      have ha : 10 * b ^ 2 + 4 ≤ (10 * b ^ 2 + 4) ^ 2 :=
        Nat.le_self_pow (by decide : 2 ≠ 0) _
      have hb : 32 * (10 * b ^ 2 + 4) ^ 2 ≤ 32 * (10 * b ^ 2 + 4) ^ 2 * (4 * b + 30) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h4 : (2 ^ (10 * b ^ 2 + 4)) ^ 4 ≤ n := by
      calc
        (2 ^ (10 * b ^ 2 + 4)) ^ 4 = 2 ^ (4 * (10 * b ^ 2 + 4)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (2 * L n) := Nat.pow_le_pow_right (by decide) hexp
        _ ≤ n := by
          have : 2 * L n ≤ Nat.log 2 n := by rw [hL_eq]; omega
          exact (Nat.pow_le_pow_right (by decide) this).trans (Nat.pow_log_le_self 2 (by omega))
    have h2 : (2 ^ (10 * b ^ 2 + 4)) ^ 2 ≤ n.sqrt := by
      refine Nat.le_sqrt'.mpr ?_
      rw [← pow_mul]
      exact h4
    have h1 : 2 ^ (10 * b ^ 2 + 4) ≤ n.sqrt.sqrt := Nat.le_sqrt'.mpr h2
    omega
  have hreg1_T : ∀ q : ℕ, 3 ≤ q → Odd q → q ≤ 15 * D →
      |T n (2 * q)| ≤ 1 / (2 ^ 27 * (L n : ℝ)) := by
    intro q hq3 hqOdd hqLe
    have hr_le : Nat.log 2 q ≤ 10 * b ^ 2 + 4 := by
      have hqlt : q < 2 ^ (10 * b ^ 2 + 4) := lt_of_le_of_lt hqLe h15D_lt
      have := Nat.log_lt_of_lt_pow (by omega : q ≠ 0) hqlt
      omega
    have hr1 : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) (by omega)
    have h56 : 56 * Nat.log 2 q ≤ L n := by
      have ha : 10 * b ^ 2 + 4 ≤ (10 * b ^ 2 + 4) ^ 2 :=
        Nat.le_self_pow (by decide : 2 ≠ 0) _
      have hb : 64 * (10 * b ^ 2 + 4) ^ 2 ≤ 32 * (10 * b ^ 2 + 4) ^ 2 * (4 * b + 30) := by
        calc
          64 * (10 * b ^ 2 + 4) ^ 2 = 32 * (10 * b ^ 2 + 4) ^ 2 * 2 := by ring
          _ ≤ 32 * (10 * b ^ 2 + 4) ^ 2 * (4 * b + 30) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hT := T_regime1_bound n q hn4 hq3 hqOdd (hqLe.trans h15D_le_H) h56
    have hexp_arg : (4 * (b : ℝ) + 30) ≤ (L n : ℝ) / (32 * (Nat.log 2 q : ℝ) ^ 2) := by
      have hrpos : (0 : ℝ) < (Nat.log 2 q : ℝ) := by exact_mod_cast hr1
      rw [le_div_iff₀ (by positivity)]
      have h1 : (Nat.log 2 q : ℝ) ≤ (10 * (b : ℝ) ^ 2 + 4) := by exact_mod_cast hr_le
      have h2 : 32 * (10 * (b : ℝ) ^ 2 + 4) ^ 2 * (4 * (b : ℝ) + 30) ≤ (L n : ℝ) := by
        exact_mod_cast hpoly5
      have h3 : (Nat.log 2 q : ℝ) ^ 2 ≤ (10 * (b : ℝ) ^ 2 + 4) ^ 2 :=
        pow_le_pow_left₀ hrpos.le h1 2
      calc
        (4 * (b : ℝ) + 30) * (32 * (Nat.log 2 q : ℝ) ^ 2)
            ≤ (4 * (b : ℝ) + 30) * (32 * (10 * (b : ℝ) ^ 2 + 4) ^ 2) := by gcongr
        _ = 32 * (10 * (b : ℝ) ^ 2 + 4) ^ 2 * (4 * (b : ℝ) + 30) := by ring
        _ ≤ (L n : ℝ) := h2
    have hexp_le : Real.exp (-(L n : ℝ) / (32 * (Nat.log 2 q : ℝ) ^ 2)) ≤
        Real.exp (-((4 * b + 30 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      push_cast
      linarith
    have hexp_num : Real.exp (-((4 * b + 30 : ℕ) : ℝ)) ≤ 1 / ((2 : ℝ) ^ (4 * b + 30)) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (two_pow_le_exp_nat (4 * b + 30))
    have hL_pow3 : ((L n : ℝ) + 1) * (4 * (L n : ℝ) + 42) * (L n : ℝ) ≤ 8 * (L n : ℝ) ^ 3 := by
      have hL100 : (100 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast (show 100 ≤ L n by omega)
      have h1 : (L n : ℝ) + 1 ≤ (3 / 2 : ℝ) * (L n : ℝ) := by linarith
      have h2 : 4 * (L n : ℝ) + 42 ≤ 5 * (L n : ℝ) := by linarith
      have h3 : ((L n : ℝ) + 1) * (4 * (L n : ℝ) + 42) ≤ 8 * (L n : ℝ) ^ 2 := by
        nlinarith only [h1, h2, hL100]
      calc
        ((L n : ℝ) + 1) * (4 * (L n : ℝ) + 42) * (L n : ℝ)
            ≤ (8 * (L n : ℝ) ^ 2) * (L n : ℝ) := by gcongr
        _ = 8 * (L n : ℝ) ^ 3 := by ring
    have hL3_lt : (L n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (4 * b) := by
      have h1 : (L n : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hL_lt_2b.le
      calc
        (L n : ℝ) ^ 3 ≤ ((2 : ℝ) ^ b) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
        _ = (2 : ℝ) ^ (3 * b) := by rw [← pow_mul, mul_comm]
        _ ≤ (2 : ℝ) ^ (4 * b) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hLr_pos : (0 : ℝ) < (L n : ℝ) := by exact_mod_cast (by omega : 0 < L n)
    apply hT.trans
    have hstep1 : ((L n : ℝ) + 1) * (4 * (L n : ℝ) + 42) *
        Real.exp (-(L n : ℝ) / (32 * (Nat.log 2 q : ℝ) ^ 2)) ≤
        ((L n : ℝ) + 1) * (4 * (L n : ℝ) + 42) / (2 : ℝ) ^ (4 * b + 30) := by
      calc
        _ ≤ ((L n : ℝ) + 1) * (4 * (L n : ℝ) + 42) * (1 / (2 : ℝ) ^ (4 * b + 30)) :=
          mul_le_mul_of_nonneg_left (hexp_le.trans hexp_num) (by positivity)
        _ = _ := by ring
    apply hstep1.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow_split : (2 : ℝ) ^ (4 * b + 30) = (2 : ℝ) ^ (4 * b) * (2 : ℝ) ^ 30 := pow_add 2 (4 * b) 30
    rw [hpow_split, one_mul]
    calc
      ((L n : ℝ) + 1) * (4 * (L n : ℝ) + 42) * (2 ^ 27 * (L n : ℝ))
          = 2 ^ 27 * (((L n : ℝ) + 1) * (4 * (L n : ℝ) + 42) * (L n : ℝ)) := by ring
      _ ≤ 2 ^ 27 * (8 * (L n : ℝ) ^ 3) := by gcongr
      _ ≤ 2 ^ 27 * (8 * (2 : ℝ) ^ (4 * b)) := by gcongr
      _ = (2 : ℝ) ^ (4 * b) * (2 : ℝ) ^ 30 := by ring
  -- Step 3: Bound the inner sum over d0 and S
  have hinner : |∑ h ∈ R n, (M n h - W h) * (V n h - avgV n h)| ≤ 1 / 1000000 := by
    apply (main_sum_le_T n).trans
    have hd0_bound : ∀ d0 ∈ d0Set,
        (2 : ℝ) * (|T n (2 * d0)| +
          ∑ S ∈ (primes7 (L n)).powerset, coeffS S * |T n (2 * d0 * prodS S)|) ≤ 1 / 4000000 := by
      intro d0 hd0
      have hd0_odd : Odd d0 := by fin_cases hd0 <;> decide
      have hd0_pos : 1 ≤ d0 := by fin_cases hd0 <;> omega
      have hd0_le15 : d0 ≤ 15 := by fin_cases hd0 <;> omega
      have hT0 : |T n (2 * d0)| ≤ 1 / (2 ^ 27 * (L n : ℝ)) := by
        by_cases h1 : d0 = 1
        · subst h1
          rw [mul_one, T_two_eq_zero, abs_zero]
          positivity
        · have hd3 : 3 ≤ d0 := by fin_cases hd0 <;> omega
          have hdLe : d0 ≤ 15 * D := by
            have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
            calc
              d0 = d0 * 1 := (mul_one d0).symm
              _ ≤ 15 * D := Nat.mul_le_mul hd0_le15 hD1
          exact hreg1_T d0 hd3 hd0_odd hdLe
      let Psmall := (primes7 (L n)).powerset.filter (fun S => prodS S ≤ D)
      let Plarge := (primes7 (L n)).powerset.filter (fun S => ¬ prodS S ≤ D)
      have hsplitS :
          (∑ S ∈ (primes7 (L n)).powerset, coeffS S * |T n (2 * d0 * prodS S)|) =
            (∑ S ∈ Psmall, coeffS S * |T n (2 * d0 * prodS S)|) +
            (∑ S ∈ Plarge, coeffS S * |T n (2 * d0 * prodS S)|) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hsmall_bound :
          (∑ S ∈ Psmall, coeffS S * |T n (2 * d0 * prodS S)|) ≤ 1 / 2 ^ 27 := by
        have hterm : ∀ S ∈ Psmall,
            coeffS S * |T n (2 * d0 * prodS S)| ≤ coeffS S * (1 / (2 ^ 27 * (L n : ℝ))) := by
          intro S hS
          have hSsub : S ⊆ primes7 (L n) := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          have hSle : prodS S ≤ D := (Finset.mem_filter.mp hS).2
          have hqOdd : Odd (d0 * prodS S) := hd0_odd.mul (odd_prodS (L n) S hSsub)
          have hqLe : d0 * prodS S ≤ 15 * D := Nat.mul_le_mul hd0_le15 hSle
          have hT_le : |T n (2 * (d0 * prodS S))| ≤ 1 / (2 ^ 27 * (L n : ℝ)) := by
            by_cases hq1 : d0 * prodS S = 1
            · rw [hq1, mul_one, T_two_eq_zero, abs_zero]; positivity
            · have hq3 : 3 ≤ d0 * prodS S := by
                rcases hqOdd with ⟨m, hm⟩
                omega
              exact hreg1_T (d0 * prodS S) hq3 hqOdd hqLe
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hT_le (coeffS_nonneg (L n) S hSsub)
        calc
          _ ≤ ∑ S ∈ Psmall, coeffS S * (1 / (2 ^ 27 * (L n : ℝ))) := Finset.sum_le_sum hterm
          _ = (∑ S ∈ Psmall, coeffS S) * (1 / (2 ^ 27 * (L n : ℝ))) := (Finset.sum_mul ..).symm
          _ ≤ (∑ S ∈ (primes7 (L n)).powerset, coeffS S) * (1 / (2 ^ 27 * (L n : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro S hS _
              exact coeffS_nonneg (L n) S (Finset.mem_powerset.mp hS)
          _ ≤ (L n : ℝ) * (1 / (2 ^ 27 * (L n : ℝ))) :=
              mul_le_mul_of_nonneg_right (prod_coeffS_total (L n) hL1) (by positivity)
          _ = 1 / 2 ^ 27 := by
              have hLr : (L n : ℝ) ≠ 0 := by exact_mod_cast (by omega : L n ≠ 0)
              field_simp [hLr]
      have hlarge_bound :
          (∑ S ∈ Plarge, coeffS S * |T n (2 * d0 * prodS S)|) ≤ 1 / 2 ^ 27 := by
        have hterm : ∀ S ∈ Plarge,
            coeffS S * |T n (2 * d0 * prodS S)| ≤ coeffS S * (2 * ((L n : ℝ) + 1) ^ 2) := by
          intro S hS
          have hSsub : S ⊆ primes7 (L n) := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          have hq1 : 1 ≤ d0 * prodS S := by
            have hodd := odd_prodS (L n) S hSsub
            have hp1 : 1 ≤ prodS S := by rcases hodd with ⟨m, hm⟩; omega
            exact Nat.mul_pos hd0_pos hp1
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (T_universal_bound n (d0 * prodS S) hn4 hq1)
            (coeffS_nonneg (L n) S hSsub)
        have hPlarge_eq : Plarge = (primes7 (L n)).powerset.filter (fun S => 2 ^ (10 * b ^ 2) < prodS S) := by
          ext S; simp [Plarge, D]
        have htail := rankin_tail_bound (L n) b hL1 (by omega) hL_lt_2b.le
        have hL_le : (L n : ℝ) + 1 ≤ 2 * (L n : ℝ) := by
          have : (1 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast hL1
          linarith
        have hL4 : 2 * ((L n : ℝ) + 1) ^ 2 * (L n : ℝ) ^ 2 ≤ 8 * (2 : ℝ) ^ (4 * b) := by
          have h1 : (L n : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hL_lt_2b.le
          have h2 : ((L n : ℝ) + 1) ^ 2 ≤ 4 * (L n : ℝ) ^ 2 := by
            nlinarith only [hL_le, Nat.cast_nonneg (α := ℝ) (L n)]
          have h3 : (L n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * b) := by
            calc
              (L n : ℝ) ^ 4 ≤ ((2 : ℝ) ^ b) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
              _ = (2 : ℝ) ^ (4 * b) := by rw [← pow_mul, mul_comm]
          calc
            2 * ((L n : ℝ) + 1) ^ 2 * (L n : ℝ) ^ 2
                ≤ 2 * (4 * (L n : ℝ) ^ 2) * (L n : ℝ) ^ 2 := by gcongr
            _ = 8 * (L n : ℝ) ^ 4 := by ring
            _ ≤ 8 * (2 : ℝ) ^ (4 * b) := by gcongr
        have h2b_ge : (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ (6 * b) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc
          _ ≤ ∑ S ∈ Plarge, coeffS S * (2 * ((L n : ℝ) + 1) ^ 2) := Finset.sum_le_sum hterm
          _ = (∑ S ∈ Plarge, coeffS S) * (2 * ((L n : ℝ) + 1) ^ 2) := (Finset.sum_mul ..).symm
          _ ≤ ((L n : ℝ) ^ 2 / (2 : ℝ) ^ (10 * b)) * (2 * ((L n : ℝ) + 1) ^ 2) := by
              rw [hPlarge_eq]
              exact mul_le_mul_of_nonneg_right htail (by positivity)
          _ = (2 * ((L n : ℝ) + 1) ^ 2 * (L n : ℝ) ^ 2) / (2 : ℝ) ^ (10 * b) := by ring
          _ ≤ (8 * (2 : ℝ) ^ (4 * b)) / (2 : ℝ) ^ (10 * b) :=
              div_le_div_of_nonneg_right hL4 (by positivity)
          _ = 8 / (2 : ℝ) ^ (6 * b) := by
              have h10 : (2 : ℝ) ^ (10 * b) = (2 : ℝ) ^ (4 * b) * (2 : ℝ) ^ (6 * b) := by
                rw [← pow_add]; congr 1; omega
              rw [h10]
              field_simp
          _ ≤ 8 / (2 : ℝ) ^ 30 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2b_ge
          _ = 1 / 2 ^ 27 := by norm_num
      have hT0' : |T n (2 * d0)| ≤ 1 / 2 ^ 27 := by
        apply hT0.trans
        have hLr1 : (1 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast hL1
        have : (2 : ℝ) ^ 27 ≤ (2 : ℝ) ^ 27 * (L n : ℝ) :=
          le_mul_of_one_le_right (by positivity) hLr1
        exact one_div_le_one_div_of_le (by positivity) this
      rw [hsplitS]
      have hnum : (2 : ℝ) * (1 / 2 ^ 27 + (1 / 2 ^ 27 + 1 / 2 ^ 27)) ≤ 1 / 4000000 := by
        norm_num
      linarith
    calc
      ∑ d0 ∈ d0Set, (2 : ℝ) *
          (|T n (2 * d0)| +
            ∑ S ∈ (primes7 (L n)).powerset, coeffS S * |T n (2 * d0 * prodS S)|)
          ≤ ∑ _d0 ∈ d0Set, (1 / 4000000 : ℝ) := Finset.sum_le_sum hd0_bound
      _ = 1 / 1000000 := by
          simp only [d0Set, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
            Finset.sum_singleton]
          norm_num
  -- Step 4: Combine main term and h-truncation
  have hsplit_main :
      2 * (∑ h ∈ R n, ((↑(n + 1 - h) : ℝ) * (M n h - W h)) * (V n h - avgV n h)) =
        2 * ((n + 1 : ℕ) : ℝ) * (∑ h ∈ R n, (M n h - W h) * (V n h - avgV n h)) -
        2 * (∑ h ∈ R n, (h : ℝ) * (M n h - W h) * (V n h - avgV n h)) := by
    have h1 : ((n + 1 : ℕ) : ℝ) * (∑ h ∈ R n, (M n h - W h) * (V n h - avgV n h)) -
        (∑ h ∈ R n, (h : ℝ) * (M n h - W h) * (V n h - avgV n h)) =
        ∑ h ∈ R n, ((↑(n + 1 - h) : ℝ) * (M n h - W h)) * (V n h - avgV n h) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro h hh
      have hhN : h ≤ n := by
        have h1 : h ≤ n.sqrt.sqrt := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2
        exact h1.trans ((Nat.sqrt_le_self n.sqrt).trans (Nat.sqrt_le_self n))
      rw [Nat.cast_sub (by omega : h ≤ n + 1)]
      ring
    linarith
  rw [hsplit_main]
  have hterm1 : 2 * ((n + 1 : ℕ) : ℝ) * (∑ h ∈ R n, (M n h - W h) * (V n h - avgV n h)) ≤
      (n : ℝ) / 294912 := by
    have hsum_le : (∑ h ∈ R n, (M n h - W h) * (V n h - avgV n h)) ≤ 1 / 1000000 :=
      (abs_le.mp hinner).2
    have h2n1 : 2 * ((n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      push_cast
      linarith
    calc
      2 * ((n + 1 : ℕ) : ℝ) * (∑ h ∈ R n, (M n h - W h) * (V n h - avgV n h))
          ≤ 2 * ((n + 1 : ℕ) : ℝ) * (1 / 1000000) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 3 * (n : ℝ) * (1 / 1000000) := mul_le_mul_of_nonneg_right h2n1 (by norm_num)
      _ ≤ (n : ℝ) / 294912 := by
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
  have hterm2 := (abs_le.mp htrunc).1
  linarith

end
end Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

theorem Conjectures.Cuts.Task588ec683a63e78fb23171be6 :
    have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); let x13 (n : ℕ) := (Finset.Icc (max (x6 n ^ 2 + 1) ⌊Real.exp ((x6 n : ℝ)/16)⌋₊) n.sqrt.sqrt).filter Even; have x15 : ℕ → ℕ → ℝ := fun (x15 x16 : ℕ) =>   have x17 : Finset ℕ := {x17 ∈ x13 x15 | Nat.log (2 : ℕ) x17 = Nat.log (2 : ℕ) x16};   (∑ x18 ∈ x17, x9 x15 x18) / ↑x17.card; let M (n h : ℕ) : ℝ := x11 h * ∏ p ∈ (Finset.Icc 7 (x6 n)).filter Nat.Prime,
      ((p:ℝ) * ((p:ℝ) - (if p ∣ h then 1 else 2))) / ((p:ℝ)-1)^2;
    ∃ N : ℕ, ∀ n ≥ N, Even n → 2 * (∑ h ∈ x13 n, ((↑(n+1-h):ℝ) * (M n h - x11 h)) * (x9 n h - x15 n h)) ≤ (n:ℝ)/147456 := by
  exact Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux.main_bound
