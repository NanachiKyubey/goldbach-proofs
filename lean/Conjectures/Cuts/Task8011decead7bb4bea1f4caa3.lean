import Mathlib
import Conjectures.Goldbach.ArcDisjoint
import Conjectures.TwinPrimes.UnconditionalShort
import Conjectures.Goldbach.RamanujanCoprimeMoebius
import Conjectures.Goldbach.RamPrimePower
import Conjectures.Goldbach.RamCrt

namespace Conjectures.Cuts.Task8011decead7bb4bea1f4caa3_aux
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
def weight (j : ℕ) : ℝ := if j.Prime then Real.log j else 0
def lower (n : ℕ) : ℕ := (n - 1) / 3
def upper (n : ℕ) : ℕ := 2 * n / 3
def cutoff (n : ℕ) : ℕ := Nat.log 2 (n + 2) ^ 2
def cap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
def units (q : ℕ) : Finset ℕ := (range q).filter (fun a => a.Coprime q)
def center (q a : ℕ) : ℝ := (a : ℝ) / q
def width (n q : ℕ) : ℝ := (cutoff n : ℝ) / ((q : ℝ) * n)
def window (n q a : ℕ) : Set ℝ :=
  Set.Icc (center q a - width n q) (center q a + width n q)
def arcs (n Q : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
  |t - (a : ℝ) / q| ≤ width n q}
def wave (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Ioc (lower n) (upper n), (weight j : ℂ) * phase ((j : ℝ) * t)
def kernel (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Ioc (lower n) (upper n), phase ((j : ℝ) * t)
def twist (n : ℕ) (t : ℝ) : ℂ := wave n t ^ 2 * phase (-(n : ℝ) * t)
def contribution (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (((arcs n (cutoff n))ᶜ ∩ arcs n (cap n)).indicator (twist n)) t

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem phase_cont : Continuous phase := by unfold phase; fun_prop
theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_char (q h a : ℕ) [NeZero q] :
    phase ((h : ℝ) * a / q) = ZMod.stdAddChar ((h : ZMod q) * (a : ZMod q)) := by
  have hh := ZMod.stdAddChar_coe (N := q) ((h * a : ℕ) : ℤ)
  push_cast at hh
  rw [hh]
  unfold phase
  push_cast
  congr 1
  ring

theorem phase_step (m : ℕ) (β : ℝ) :
    ‖phase (((m + 1 : ℕ) : ℝ) * β) - phase ((m : ℝ) * β)‖ ≤
      2 * Real.pi * |β| := by
  rw [show (((m + 1 : ℕ) : ℝ) * β) = (m : ℝ) * β + β by push_cast; ring, phase_add,
    ← mul_sub_one, norm_mul, phase_norm, one_mul]
  unfold phase
  rw [mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem units_mem {q a : ℕ} : a ∈ units q ↔ a < q ∧ a.Coprime q := by
  simp [units]

theorem units_card (q : ℕ) : (units q).card = q.totient := by
  simp [units, Nat.totient_eq_card_coprime, Nat.coprime_comm]

theorem units_pos {q a : ℕ} (hq : 1 < q) (ha : a ∈ units q) : 0 < a := by
  by_contra! hh
  have hz : a = 0 := by omega
  have hc := (units_mem.mp ha).2
  simp [hz] at hc
  omega

theorem twist_cont (n : ℕ) : Continuous (twist n) :=
  ((continuous_finsetSum _ fun _ _ => continuous_const.mul
    (phase_cont.comp (continuous_const.mul continuous_id))).pow 2).mul
    (phase_cont.comp (continuous_const.mul continuous_id))

theorem wave_shape (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (∑ j ∈ range (n + 1), (((if n ≤ 3 * j ∧ 3 * j ≤ 2 * n ∧ j.Prime
      then Real.log (j : ℝ) else 0) : ℝ) : ℂ) * phase ((j : ℝ) * t)) = wave n t := by
  unfold wave
  rw [← show (range (n + 1)).filter (fun j => lower n < j ∧ j ≤ upper n) =
      Ioc (lower n) (upper n) by
    ext j
    simp only [mem_filter, mem_range, mem_Ioc]
    have hb : upper n ≤ n := by unfold upper; omega
    omega, sum_filter]
  apply sum_congr rfl
  intro j hj
  have he : (lower n < j ∧ j ≤ upper n) ↔ (n ≤ 3 * j ∧ 3 * j ≤ 2 * n) := by
    unfold lower upper
    omega
  by_cases h : n ≤ 3 * j ∧ 3 * j ≤ 2 * n
  · simp [he, h, weight]
  · have hn' : ¬(n ≤ 3 * j ∧ 3 * j ≤ 2 * n ∧ j.Prime) :=
      fun hh => h ⟨hh.1, hh.2.1⟩
    simp only [he, ite_eq_right h, ite_eq_right hn', Complex.ofReal_zero, zero_mul]

theorem width_pos (n q : ℕ) : 0 ≤ width n q := by unfold width; positivity

theorem mem_window {n q a : ℕ} {t : ℝ} :
    t ∈ window n q a ↔ |t - (a : ℝ) / q| ≤ width n q := by
  unfold window center
  rw [Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem center_unique {n q r a b : ℕ} {t : ℝ}
    (hs : 2 * cap n ^ 2 < n) (hQ : cutoff n ≤ cap n)
    (hq : 0 < q) (hr : 0 < r) (hqU : q ≤ cap n) (hrU : r ≤ cap n)
    (ha : a.Coprime q) (hb : b.Coprime r)
    (hta : t ∈ window n q a) (htb : t ∈ window n r b) : q = r ∧ a = b := by
  have hw (d : ℕ) : width n d ≤ (cap n : ℝ) / ((d : ℝ) * n) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hQ) (by positivity)
  have he : a * r = b * q := by
    by_contra hne
    exact (not_lt_of_ge ((mem_window.mp htb).trans (hw r)))
      (Conjectures.Goldbach.ArcDisjoint a b q r (cap n) n t hq hr hqU hrU
        hs hne ((mem_window.mp hta).trans (hw q)))
  have hqr : q ∣ r := ha.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
  have hrq : r ∣ q := hb.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr hrq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq he⟩

theorem indicator_split {n : ℕ} (hQ1 : 1 ≤ cutoff n) (hQ : cutoff n ≤ cap n)
    (hs : 2 * cap n ^ 2 < n) (t : ℝ) :
    ((arcs n (cutoff n))ᶜ ∩ arcs n (cap n)).indicator (twist n) t =
      ∑ q ∈ Ioc (cutoff n) (cap n), ∑ a ∈ units q, (window n q a).indicator (twist n) t := by
  let A := (arcs n (cutoff n))ᶜ ∩ arcs n (cap n)
  have hmem {q a : ℕ} (hq : q ∈ Ioc (cutoff n) (cap n)) (ha : a ∈ units q)
      (ht : t ∈ window n q a) : t ∈ A := by
    obtain ⟨hQq, hqU⟩ := mem_Ioc.mp hq
    obtain ⟨haq, hcop⟩ := units_mem.mp ha
    refine ⟨?_, ⟨q, a, by omega, hqU, haq.le, hcop, mem_window.mp ht⟩⟩
    rintro ⟨r, b, hr, hrQ, _, hbc, hb⟩
    have he := center_unique hs hQ (by omega) hr hqU (hrQ.trans hQ)
      hcop hbc ht (mem_window.mpr hb)
    omega
  change A.indicator (twist n) t = _
  by_cases hA : t ∈ A
  · obtain ⟨hnQ, q, a, hq1, hqU, haq, hcop, ht⟩ := hA
    have hQq : cutoff n < q := by
      by_contra! hh
      exact hnQ ⟨q, a, hq1, hh, haq, hcop, ht⟩
    have haq' : a < q := by
      by_contra! he
      have : a = q := by omega
      simp [this] at hcop
      omega
    have hq := mem_Ioc.mpr ⟨hQq, hqU⟩
    have ha := units_mem.mpr ⟨haq', hcop⟩
    have hw := mem_window.mpr ht
    rw [Set.indicator_of_mem (show t ∈ A from ⟨hnQ, q, a, hq1, hqU, haq, hcop, ht⟩)]
    symm
    calc
      _ = ∑ b ∈ units q, (window n q b).indicator (twist n) t := by
        apply sum_eq_single_of_mem q hq
        intro r hr hrq
        apply sum_eq_zero
        intro b hb
        apply Set.indicator_of_notMem
        intro hb'
        exact hrq (center_unique hs hQ (by have := (mem_Ioc.mp hr).1; omega)
          hq1 (mem_Ioc.mp hr).2 hqU (units_mem.mp hb).2 hcop hb' hw).1
      _ = (window n q a).indicator (twist n) t := by
        apply sum_eq_single_of_mem a ha
        intro b hb hba
        apply Set.indicator_of_notMem
        intro hb'
        exact hba (center_unique hs hQ hq1 hq1 hqU hqU (units_mem.mp hb).2 hcop hb' hw).2
      _ = _ := Set.indicator_of_mem hw _
  · rw [Set.indicator_of_notMem hA]
    symm
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro a ha
    exact Set.indicator_of_notMem (fun hw => hA (hmem hq ha hw)) _

theorem window_bounds {n q a : ℕ} (hQ : cutoff n ≤ n) (hq : 1 < q)
    (ha : a ∈ units q) :
    0 ≤ center q a - width n q ∧ center q a + width n q ≤ 1 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hapos : (1 : ℝ) ≤ a := by exact_mod_cast units_pos hq ha
  have haq : (a : ℝ) + 1 ≤ q := by exact_mod_cast (units_mem.mp ha).1
  have hw : width n q ≤ 1 / (q : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [width]
    · unfold width
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_div_iff₀ (mul_pos hqr hnr) hqr]
      have h : (cutoff n : ℝ) ≤ n := by exact_mod_cast hQ
      nlinarith [mul_le_mul_of_nonneg_right h hqr.le]
  have ha1 : 1 / (q : ℝ) ≤ center q a := div_le_div_of_nonneg_right hapos hqr.le
  have ha2 : center q a + 1 / (q : ℝ) ≤ 1 := by
    unfold center
    rw [← add_div, div_le_one hqr]
    exact haq
  constructor <;> linarith

theorem integrate_window {n q a : ℕ} (hQ : cutoff n ≤ n) (hq : 1 < q)
    (ha : a ∈ units q) (F : ℝ → ℂ) :
    (∫ t in (0 : ℝ)..1, (window n q a).indicator F t) =
      ∫ β in -width n q..width n q, F (center q a + β) := by
  obtain ⟨hlo, hhi⟩ := window_bounds hQ hq ha
  have hw := width_pos n q
  rw [intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    window, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.Icc_inter_Icc, max_eq_left hlo, min_eq_left hhi]
  have he : center q a + -width n q = center q a - width n q := by ring
  rw [he, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc]

theorem contribution_split {n : ℕ} (hQ1 : 1 ≤ cutoff n) (hQU : cutoff n ≤ cap n)
    (hQn : cutoff n ≤ n) (hs : 2 * cap n ^ 2 < n) :
    contribution n =
      ∑ q ∈ Ioc (cutoff n) (cap n), ∑ a ∈ units q,
        ∫ β in -width n q..width n q, twist n (center q a + β) := by
  have hi (q a : ℕ) : IntervalIntegrable ((window n q a).indicator (twist n)) volume 0 1 :=
    ⟨((twist_cont n).intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      ((twist_cont n).intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  unfold contribution
  simp_rw [indicator_split hQ1 hQU hs]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro q hq
    rw [intervalIntegral.integral_finsetSum fun a _ => hi q a]
    apply sum_congr rfl
    intro a ha
    exact integrate_window hQn (hQ1.trans_lt (mem_Ioc.mp hq).1) ha _
  · intro q _
    exact ⟨integrable_finsetSum _ fun a _ => (hi q a).1, integrable_finsetSum _ fun a _ => (hi q a).2⟩

open scoped ComplexConjugate
open OAI.LargePrimeGaps GoldbachRoughFifth

def discrepancy (q r j : ℕ) : ℝ :=
  (if Nat.mod j q = r then weight j else 0) - 1 / (q.totient : ℝ)
def delta (n q r : ℕ) (β : ℝ) : ℂ :=
  ∑ j ∈ Ioc (lower n) (upper n), (discrepancy q r j : ℂ) * phase ((j : ℝ) * β)
def model (n q : ℕ) (β : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * kernel n β

theorem char_conj {q : ℕ} [NeZero q] (z : ZMod q) :
    conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem char_sum {q : ℕ} [NeZero q] (z : ZMod q) :
    ∑ a : ZMod q, ZMod.stdAddChar (a * z) = if z = 0 then (q : ℂ) else 0 := by
  rcases eq_or_ne z 0 with rfl | hn
  · simp [ZMod.card]
  · rw [ite_eq_right hn]
    simpa only [AddChar.mulShift_apply, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hn)

theorem char_sum_range {q : ℕ} [NeZero q] (z : ZMod q) :
    ∑ a ∈ range q, ZMod.stdAddChar ((a : ZMod q) * z) =
      if z = 0 then (q : ℂ) else 0 := by
  calc
    _ = ∑ a : ZMod q, ZMod.stdAddChar (a * z) := by
      apply sum_bij (fun (a : ℕ) _ => (a : ZMod q))
      · intro a ha
        exact mem_univ _
      · intro a ha b hb hab
        simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)]
          using congrArg ZMod.val hab
      · intro a _
        exact ⟨a.val, mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
      · intros
        rfl
    _ = _ := char_sum z

theorem residue_parseval {q : ℕ} (hq : 0 < q) {s : Finset ℕ}
    (hs : s ⊆ range q) (d : ℕ → ℂ) :
    (∑ a ∈ range q, ‖∑ r ∈ s, d r * phase ((r : ℝ) * a / q)‖ ^ 2) =
      (q : ℝ) * ∑ r ∈ s, ‖d r‖ ^ 2 := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  have hnrm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.ofReal_pow, Complex.mul_conj']
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hnrm,
    phase_char, map_sum, map_mul, char_conj, sum_mul_sum]
  rw [sum_comm]
  conv_lhs => enter [2, r]; rw [sum_comm]
  simp_rw [show ∀ a r t : ℕ, d r * ZMod.stdAddChar ((r : ZMod q) * (a : ZMod q)) *
      (conj (d t) * ZMod.stdAddChar (-((t : ZMod q) * (a : ZMod q)))) =
      (d r * conj (d t)) * ZMod.stdAddChar ((a : ZMod q) * ((r : ZMod q) - (t : ZMod q))) by
    intro a r t
    calc
      _ = (d r * conj (d t)) *
          (ZMod.stdAddChar ((r : ZMod q) * (a : ZMod q)) *
            ZMod.stdAddChar (-((t : ZMod q) * (a : ZMod q)))) := by ring
      _ = _ := by
        rw [← AddChar.map_add_eq_mul]
        congr 2
        ring]
  simp_rw [← mul_sum, char_sum_range]
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [sum_eq_single_of_mem r hr]
  · simp only [sub_self, ite_true]
    ring
  · intro t ht htr
    have hne : (r : ZMod q) - (t : ZMod q) ≠ 0 := by
      intro h
      have hh := congrArg ZMod.val (sub_eq_zero.mp h)
      rw [ZMod.val_natCast_of_lt (mem_range.mp (hs hr)),
        ZMod.val_natCast_of_lt (mem_range.mp (hs ht))] at hh
      exact htr hh.symm
    simp [hne]

theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  by_cases h : j.Prime
  · simp [weight, h, Real.log_nonneg (by exact_mod_cast h.one_le : (1 : ℝ) ≤ j)]
  · simp [weight, h]

theorem weight_le {j n : ℕ} (hj : j ≤ n) (hn : 1 ≤ n) : weight j ≤ Real.log n := by
  by_cases h : j.Prime
  · simp only [weight, h, ite_true]
    exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hj)
  · simpa [weight, h] using Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)

theorem kernel_bound (n : ℕ) (β : ℝ) : ‖kernel n β‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_norm, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, upper]
  exact_mod_cast (show 2 * n / 3 - lower n ≤ n by omega)

theorem discrepancy_mass {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q) (β : ℝ) :
    (∑ r ∈ units q, ‖delta n q r β‖) ≤ (n : ℝ) * (Real.log n + 1) := by
  classical
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  calc
    _ ≤ ∑ r ∈ units q, ∑ j ∈ Ioc (lower n) (upper n),
        ((if Nat.mod j q = r then weight j else 0) + 1 / (q.totient : ℝ)) := by
      apply sum_le_sum
      intro r _
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      unfold discrepancy
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (by split_ifs <;> simp [weight_nonneg]),
          abs_of_nonneg (by positivity)])
    _ = ∑ j ∈ Ioc (lower n) (upper n), ((∑ r ∈ units q,
        (if Nat.mod j q = r then weight j else 0)) + 1) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_add_distrib, sum_const, units_card, nsmul_eq_mul]
      field_simp
    _ ≤ ∑ j ∈ Ioc (lower n) (upper n), (Real.log n + 1) := by
      apply sum_le_sum
      intro j hj
      apply add_le_add_left
      refine le_trans ?_ (weight_le (j := j) (by have := (mem_Ioc.mp hj).2; unfold upper at this; omega) hn)
      by_cases hh : Nat.mod j q ∈ units q
      · rw [sum_eq_single_of_mem (Nat.mod j q) hh]
        · rw [ite_eq_left rfl]
        · intro r _ hr
          simp [Ne.symm hr]
      · rw [sum_eq_zero]
        · exact weight_nonneg _
        · intro r hr
          have hne : Nat.mod j q ≠ r := fun h => hh (h ▸ hr)
          simp [hne]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show upper n - lower n ≤ n by
        unfold upper; omega)) (by positivity [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)])

theorem wave_model {n q a : ℕ} (hq : 0 < q) (hqn : q ≤ lower n)
    (ha : a ∈ units q) (β : ℝ) :
    wave n (center q a + β) - model n q β =
      ∑ r ∈ units q, delta n q r β * phase ((r : ℝ) * a / q) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  have hram : (∑ r ∈ units q, phase ((r : ℝ) * a / q)) = (ArithmeticFunction.moebius q : ℂ) := by
    have hh : (∑ r ∈ units q, phase ((a : ℝ) * r / q)) =
        (ArithmeticFunction.moebius q : ℂ) :=
      Conjectures.Goldbach.RamanujanCoprimeMoebius q a hq (units_mem.mp ha).2
    simpa only [mul_comm (a : ℝ)] using hh
  symm
  unfold delta
  simp_rw [sum_mul]
  rw [sum_comm]
  unfold wave model kernel
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have he : ∀ r : ℕ, ((discrepancy q r j : ℝ) : ℂ) * phase ((j : ℝ) * β) *
      phase ((r : ℝ) * a / q) =
      ((if Nat.mod j q = r then (weight j : ℂ) else 0) -
        (1 / (q.totient : ℂ))) * (phase ((j : ℝ) * β) * phase ((r : ℝ) * a / q)) := by
    intro r
    simp only [discrepancy, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, apply_ite Complex.ofReal, Complex.ofReal_zero]
    ring
  simp_rw [he, sub_mul, ← mul_assoc, sum_sub_distrib, ← mul_sum]
  rw [hram]
  have hcoef : (1 / (q.totient : ℂ)) * phase ((j : ℝ) * β) * (ArithmeticFunction.moebius q : ℂ) =
      (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * phase ((j : ℝ) * β) := by ring
  rw [hcoef]
  congr 1
  by_cases hjp : j.Prime
  · have hc : j.Coprime q := hjp.coprime_iff_not_dvd.mpr fun hd =>
      (not_le_of_gt (hqn.trans_lt (mem_Ioc.mp hj).1)) (Nat.le_of_dvd hq hd)
    have hr : Nat.mod j q ∈ units q := by
      apply units_mem.mpr
      refine ⟨Nat.mod_lt _ hq, ?_⟩
      change Nat.gcd (Nat.mod j q) q = 1
      rw [← show Nat.gcd q j = Nat.gcd (Nat.mod j q) q from Nat.gcd_rec q j]
      exact hc.symm
    rw [sum_eq_single_of_mem (Nat.mod j q) hr]
    · have hm : ((Nat.mod j q : ℕ) : ZMod q) = j := ZMod.natCast_mod j q
      rw [ite_eq_left rfl, phase_char, hm, ← phase_char,
        show (j : ℝ) * (center q a + β) = (j : ℝ) * β + (j : ℝ) * a / q by unfold center; ring,
        phase_add, mul_assoc]
    · intro r _ hr'
      simp [Ne.symm hr']
  · simp [weight, hjp]

theorem wave_error_energy {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q) (hqn : q ≤ lower n)
    {β B : ℝ} (hB : ∀ r ∈ units q, ‖delta n q r β‖ ≤ B) :
    (∑ a ∈ units q, ‖wave n (center q a + β) - model n q β‖ ^ 2) ≤
      (q : ℝ) * ((n : ℝ) * (Real.log n + 1)) * B := by
  have hsub : units q ⊆ range q := fun _ h => mem_range.mpr (units_mem.mp h).1
  have hB0 : 0 ≤ B := by
    have hφ : 0 < (units q).card := by rw [units_card]; exact Nat.totient_pos.mpr hq
    obtain ⟨r, hr⟩ := card_pos.mp hφ
    exact (norm_nonneg _).trans (hB r hr)
  calc
    _ = ∑ a ∈ units q, ‖∑ r ∈ units q, delta n q r β * phase ((r : ℝ) * a / q)‖ ^ 2 :=
      sum_congr rfl fun a ha => by rw [wave_model hq hqn ha]
    _ ≤ ∑ a ∈ range q, ‖∑ r ∈ units q, delta n q r β * phase ((r : ℝ) * a / q)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = (q : ℝ) * ∑ r ∈ units q, ‖delta n q r β‖ ^ 2 := residue_parseval hq hsub _
    _ ≤ (q : ℝ) * (B * ∑ r ∈ units q, ‖delta n q r β‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      exact sum_le_sum fun r hr => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hB r hr) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_comm B, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (discrepancy_mass hn hq β) (by positivity)) hB0

def baseError (n q m : ℕ) : ℝ :=
  (endpointError (lower n : ℝ) q : ℝ) + endpointError (m : ℝ) q +
    2 * Real.sqrt n * Real.log n
def arcError (n q : ℕ) : ℝ :=
  baseError n q (upper n) + (2 * Real.pi / (n : ℝ)) *
    ∑ m ∈ Ioc (lower n) (upper n - 1), baseError n q m

theorem baseError_nonneg {n : ℕ} (hn : 1 ≤ n) (q m : ℕ) : 0 ≤ baseError n q m := by
  unfold baseError
  have h : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  positivity

theorem prefix_discrepancy {n q r m : ℕ} (hn : 1 ≤ n)
    (hm : lower n ≤ m) (hmn : m ≤ n) (hr : r ∈ units q) :
    ‖∑ j ∈ Ioc (lower n) m, (discrepancy q r j : ℂ)‖ ≤ baseError n q m := by
  obtain ⟨hrq, hcop⟩ := units_mem.mp hr
  have hcard : (Ioc (lower n) m).card = m - lower n := Nat.card_Ioc _ _
  have he (y : ℕ) : bvAPMass ArithmeticFunction.vonMangoldt 0 y q r =
      residuePrefix ArithmeticFunction.vonMangoldt y q r := by
    simp only [bvAPMass, residuePrefix, residueSlice, Nat.mod_eq_of_lt hrq]
  have hsum : (∑ j ∈ Ioc (lower n) m, (if Nat.mod j q = r then weight j else 0)) =
      bvAPMass bvPrimeWeight (lower n) m q r := by
    simp only [bvAPMass, sum_filter, weight, bvPrimeWeight, Nat.mod_eq_of_lt hrq]
    rfl
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  unfold discrepancy
  rw [sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hm, hsum]
  have hh := bvAPMass_prime_error_from_prefix hm hmn q r (fun y => (y : ℝ) / q.totient)
  rw [he (lower n), he m] at hh
  have hmain : ((m : ℝ) - lower n) * (1 / (q.totient : ℝ)) =
      (m : ℝ) / q.totient - (lower n : ℝ) / q.totient := by ring
  rw [hmain]
  unfold baseError
  have h1 := endpointClassError_le (lower n) hrq hcop
  have h2 := endpointClassError_le m hrq hcop
  have h3 := Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  linarith only [hh, h1, h2, h3]

theorem arc_error_bound {n q r : ℕ} (hn : 1 ≤ n) (hlu : lower n < upper n)
    (hr : r ∈ units q) {β : ℝ} (hβ : |β| ≤ 1 / (n : ℝ)) :
    ‖delta n q r β‖ ≤ arcError n q := by
  classical
  let f : ℕ → ℂ := fun j => phase ((j : ℝ) * β)
  let g : ℕ → ℂ := fun j => if lower n < j then (discrepancy q r j : ℂ) else 0
  have hg (m : ℕ) : (∑ j ∈ range (m + 1), g j) =
      ∑ j ∈ Ioc (lower n) m, (discrepancy q r j : ℂ) := by
    unfold g
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  have hzero : (∑ j ∈ range (lower n + 1), g j) = 0 := by rw [hg]; simp
  have hdelta : delta n q r β = ∑ j ∈ Ioc (lower n) (upper n), f j • g j := by
    apply sum_congr rfl
    intro j hj
    simp [f, g, (mem_Ioc.mp hj).1, smul_eq_mul, mul_comm]
  rw [hdelta, sum_Ioc_by_parts f g hlu, hzero, smul_zero, sub_zero]
  have hu : upper n ≤ n := by unfold upper; omega
  refine (norm_sub_le _ _).trans ?_
  unfold arcError
  apply add_le_add
  · rw [smul_eq_mul, norm_mul, show ‖f (upper n)‖ = 1 from phase_norm _, one_mul, hg]
    exact prefix_discrepancy hn hlu.le hu hr
  · refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    rw [smul_eq_mul, norm_mul, hg]
    apply mul_le_mul
    · exact (phase_step m β).trans (by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hβ (by positivity))
    · exact prefix_discrepancy hn (mem_Ioc.mp hm).1.le ((mem_Ioc.mp hm).2.trans
        ((Nat.sub_le _ _).trans hu)) hr
    · positivity
    · positivity

theorem log_quarter {n m : ℕ} (hn : 256 ≤ n) (hm : lower n ≤ m) :
    Real.log (n : ℝ) / 2 ≤ Real.log (m : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h4 : (n : ℝ) ≤ 4 * (m : ℝ) := by
    exact_mod_cast (show n ≤ 4 * m by unfold lower at hm; omega)
  have h16 : (16 : ℝ) ≤ n := by exact_mod_cast (show 16 ≤ n by omega)
  have hm0 : (0 : ℝ) < m := by linarith
  have hm4 : 0 ≤ (m : ℝ) - 4 := by linarith
  have hh : (n : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [mul_nonneg hm4 hm0.le]
  have hl := Real.log_le_log hn0 hh
  rw [Real.log_pow] at hl
  push_cast at hl
  linarith

theorem cap_le_third_power {n m : ℕ} (hn : 256 ≤ n) (hm : lower n ≤ m) :
    cap n ≤ ⌊(m : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h256 : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h4pow : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      _ = (256 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h256 (by norm_num)
  have h4 : (n : ℝ) ≤ 4 * (m : ℝ) := by
    exact_mod_cast (show n ≤ 4 * m by unfold lower at hm; omega)
  have h3 : (n : ℝ) ^ (3 / 4 : ℝ) ≤ m := by
    have h := mul_le_mul_of_nonneg_right h4pow (Real.rpow_nonneg hn0.le (3 / 4))
    rw [← Real.rpow_add hn0, show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    linarith
  unfold cap
  apply Nat.floor_mono
  calc
    _ = ((n : ℝ) ^ (3 / 4 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_mul hn0.le]
      congr 1
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)

theorem cap_geometry {n : ℕ} (hn : 256 ≤ n) :
    cap n ≤ lower n ∧ 2 * cap n ^ 2 < n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcap := Nat.floor_le (Real.rpow_nonneg hn0.le (1 / 4 : ℝ))
  change (cap n : ℝ) ≤ _ at hcap
  have hlo : (1 : ℝ) ≤ lower n := by exact_mod_cast
    (show 1 ≤ lower n by unfold lower; omega)
  constructor
  · apply (cap_le_third_power hn (le_refl (lower n))).trans
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hlo (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ (cap n : ℝ)) hcap 2
    rw [← Real.rpow_mul_natCast hn0.le] at h
    norm_num at h
    have hroot : (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt n := by rw [Real.sqrt_eq_rpow]
    rw [hroot] at h
    have h256 : (256 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq := Real.sq_sqrt hn0.le
    have hs := Real.sqrt_nonneg (n : ℝ)
    have hbig : 2 < Real.sqrt n := by nlinarith
    have hsmall : 2 * Real.sqrt n < n := by nlinarith [mul_pos (show 0 < Real.sqrt (n : ℝ) by linarith) (sub_pos.mpr hbig)]
    exact_mod_cast (show (2 : ℝ) * (cap n : ℝ) ^ 2 < n by linarith)

theorem arcError_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ q ∈ Icc 1 (cap n), arcError n q) ≤ C * (n : ℝ) / (Real.log n) ^ 12 := by
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf (1 / 3) 12 (by norm_num) (by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.mp hBV
  let C := (1 + 2 * Real.pi) * (2 * M * 2 ^ 12 + 2)
  refine ⟨C, by unfold C; positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcost : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ 13 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hl := ((isLittleO_log_rpow_rpow_atTop 13 (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hl, eventually_ge_atTop (1 : ℕ)] with n h hn
    change (Real.log (n : ℝ)) ^ (13 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) < 1 at h
    rw [Real.rpow_ofNat] at h
    exact ((div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ (1 / 4 : ℝ))).mp h).le.trans_eq (one_mul _)
  filter_upwards [eventually_ge_atTop (256 : ℕ), hlog.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * X), hcost]
    with n hn hL hnX hcost
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcap := Nat.floor_le (Real.rpow_nonneg hn0.le (1 / 4 : ℝ))
  change (cap n : ℝ) ≤ _ at hcap
  have hE (m : ℕ) (hm : lower n ≤ m) (hmn : m ≤ n) :
      (∑ q ∈ Icc 1 (cap n), (endpointError (m : ℝ) q : ℝ)) ≤
        M * 2 ^ 12 * (n : ℝ) / (Real.log (n : ℝ)) ^ 12 := by
    have h4 : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast
      (show n ≤ 4 * m by unfold lower at hm; omega)
    have hmx : X ≤ (m : ℝ) := by linarith
    have hs := cap_le_third_power hn hm
    have hh := hX (m : ℝ) hmx
    have hl := log_quarter hn hm
    have hlm : 0 < Real.log (m : ℝ) := by linarith
    rw [Real.rpow_neg hlm.le, Real.rpow_ofNat, ← div_eq_mul_inv] at hh
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hs) (by intros; positivity)).trans
      (hh.trans ?_)
    calc
      _ ≤ M * (n : ℝ) / (Real.log (n : ℝ) / 2) ^ 12 := by
        gcongr
      _ = _ := by rw [div_pow]; field_simp
  have hcost' : (cap n : ℝ) * (2 * Real.sqrt n * Real.log (n : ℝ)) ≤
      2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 12 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 2 * ((cap n : ℝ) * Real.sqrt n * (Real.log (n : ℝ)) ^ 13) := by ring
      _ ≤ 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt n * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        gcongr
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
        rw [show (1 / 4 + 1 / 2 + 1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hbase (m : ℕ) (hm : lower n ≤ m) (hmn : m ≤ n) :
      (∑ q ∈ Icc 1 (cap n), baseError n q m) ≤
        (2 * M * 2 ^ 12 + 2) * (n : ℝ) / (Real.log (n : ℝ)) ^ 12 := by
    unfold baseError
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hlo : lower n ≤ n := by unfold lower; omega
    calc
      _ ≤ M * 2 ^ 12 * (n : ℝ) / (Real.log (n : ℝ)) ^ 12 +
          M * 2 ^ 12 * (n : ℝ) / (Real.log (n : ℝ)) ^ 12 +
          2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 12 :=
        by exact add_le_add (add_le_add (hE (lower n) le_rfl hlo) (hE m hm hmn)) hcost'
      _ = _ := by ring
  have hlu : lower n ≤ upper n := by unfold lower upper; omega
  have hu : upper n ≤ n := by unfold upper; omega
  let H := (2 * M * 2 ^ 12 + 2) * (n : ℝ) / (Real.log (n : ℝ)) ^ 12
  have hH : 0 ≤ H := by unfold H; positivity
  unfold arcError
  simp only [sum_add_distrib, ← mul_sum]
  rw [sum_comm (s := Icc 1 (cap n))]
  calc
    _ ≤ H + (2 * Real.pi / (n : ℝ)) * ∑ m ∈ Ioc (lower n) (upper n - 1), H := by
      apply add_le_add (hbase (upper n) hlu hu)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun m hm => hbase m (mem_Ioc.mp hm).1.le
        ((mem_Ioc.mp hm).2.trans ((Nat.sub_le _ _).trans hu))
    _ ≤ H + (2 * Real.pi / (n : ℝ)) * (n * H) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
      gcongr
      exact_mod_cast (show upper n - 1 - lower n ≤ n by omega)
    _ = _ := by dsimp [H, C]; field_simp

open scoped ComplexConjugate

def ramanujan (q n : ℕ) : ℂ := ∑ a ∈ units q, phase ((n : ℝ) * a / q)
def modelWeight (q : ℕ) : ℝ := if Squarefree q then 1 / (q.totient : ℝ) ^ 2 else 0

theorem phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul]

theorem ramanujan_dyadic (q k : ℕ) (hs : Squarefree q) :
    ‖ramanujan q (2 ^ k)‖ = 1 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hs
  | one => simp [ramanujan, units, phase]
  | prime_pow p j hp hj =>
    have hj1 := ((Nat.squarefree_pow_iff hp.ne_one hj.ne').mp hs).2
    subst j
    have hr : ramanujan p (2 ^ k) =
        (if p ∣ 2 ^ k then (p : ℂ) else 0) - 1 := by
      simpa [ramanujan, units, phase] using Conjectures.Goldbach.RamPrimePower p 0 (2 ^ k) hp
    rw [pow_one, hr]
    split_ifs with h
    · have : p = 2 := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two h
      subst p
      norm_num
    · norm_num
  | coprime q r hq hr hc ihq ihr =>
    have h : ramanujan (q * r) (2 ^ k) = ramanujan q (2 ^ k) * ramanujan r (2 ^ k) :=
      Conjectures.Goldbach.RamCrt q r (2 ^ k) (by omega) (by omega) hc
    rw [h, norm_mul, ihq hs.of_mul_left, ihr hs.of_mul_right, mul_one]

theorem moebius_norm_le (q : ℕ) : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))

theorem totient_power {q : ℕ} (hs : Squarefree q) :
    q ^ 3 ≤ 16 * q.totient ^ 4 := by
  let c : ℕ → ℕ := fun p => if p = 2 then 8 else if p = 3 then 2 else 1
  have hp (p : ℕ) (h : p.Prime) : p ^ 3 ≤ c p * (p - 1) ^ 4 := by
    by_cases h5 : 5 ≤ p
    · have h2 : p ≠ 2 := by omega
      have h3 : p ≠ 3 := by omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h5
      simp only [c, ite_eq_right h2, ite_eq_right h3, one_mul,
        show 5 + d - 1 = 4 + d by omega]
      have hd (a : ℕ) : 0 ≤ d ^ a := Nat.zero_le _
      nlinarith only [hd 1, hd 2, hd 3, hd 4]
    · interval_cases p <;> first | decide | contradiction
  have hpq := Nat.prod_primeFactors_of_squarefree hs
  have htq : (∏ p ∈ q.primeFactors, (p - 1)) = q.totient := by
    have h := Nat.totient_mul_prod_primeFactors q
    rw [hpq, mul_comm q] at h
    exact (Nat.eq_of_mul_eq_mul_right hs.ne_zero.bot_lt h).symm
  let s : Finset ℕ := q.primeFactors.filter (fun p => p = 2 ∨ p = 3)
  have hcs : (∏ p ∈ q.primeFactors, c p) = ∏ p ∈ s, c p := by
    symm
    apply prod_filter_of_ne
    intro p _ hp
    by_cases h2 : p = 2
    · exact Or.inl h2
    · by_cases h3 : p = 3
      · exact Or.inr h3
      · exact (hp (by simp [c, h2, h3])).elim
  have hsub : s ⊆ ({2, 3} : Finset ℕ) := by
    intro i hi
    simpa using (mem_filter.mp hi).2
  have hc : ∏ p ∈ q.primeFactors, c p ≤ 16 := by
    rw [hcs]
    refine (prod_le_prod_of_subset_of_one_le hsub fun p _ _ => ?_).trans_eq ?_
    · unfold c
      split_ifs <;> decide
    · norm_num [c]
  calc
    _ = ∏ p ∈ q.primeFactors, p ^ 3 := by rw [prod_pow, hpq]
    _ ≤ ∏ p ∈ q.primeFactors, c p * (p - 1) ^ 4 :=
      prod_le_prod fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp')
    _ = (∏ p ∈ q.primeFactors, c p) * q.totient ^ 4 := by
      rw [prod_mul_distrib, prod_pow, htq]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem modelWeight_le {q : ℕ} (hq : 0 < q) :
    modelWeight q ≤ 4 / ((q : ℝ) * Real.sqrt q) := by
  by_cases hs : Squarefree q
  · rw [modelWeight, ite_eq_left hs]
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have h : (q : ℝ) ^ 3 ≤ 16 * (q.totient : ℝ) ^ 4 := by exact_mod_cast totient_power hs
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hq0.le]
    nlinarith only [h]
  · simp [modelWeight, hs]
    positivity

theorem model_bound {n q : ℕ} (hq : 0 < q) (β : ℝ) :
    ‖model n q β‖ ≤ (n : ℝ) / q.totient := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [model, norm_mul, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (1 / (q.totient : ℝ)) * (n : ℝ) :=
      mul_le_mul (div_le_div_of_nonneg_right (moebius_norm_le q) hφ.le) (kernel_bound n β)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem model_energy {n q : ℕ} (hq : 0 < q) (β : ℝ) :
    (∑ _a ∈ units q, ‖model n q β‖ ^ 2) ≤ (n : ℝ) ^ 2 / q.totient := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [sum_const, nsmul_eq_mul, units_card]
  calc
    _ ≤ (q.totient : ℝ) * ((n : ℝ) / q.totient) ^ 2 := by
      gcongr
      exact model_bound hq β
    _ = _ := by field_simp

def modelIntegrand (n q a : ℕ) (β : ℝ) : ℂ :=
  model n q β ^ 2 * phase (-(n : ℝ) * (center q a + β))

theorem model_cont (n q : ℕ) : Continuous (model n q) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    phase_cont.comp (continuous_const.mul continuous_id))

theorem modelIntegrand_cont (n q a : ℕ) : Continuous (modelIntegrand n q a) :=
  ((model_cont n q).pow 2).mul (phase_cont.comp
    (continuous_const.mul (continuous_const.add continuous_id)))

theorem model_row_bound {q k : ℕ} (hq : 0 < q) (β : ℝ) :
    ‖∑ a ∈ units q, modelIntegrand (2 ^ k) q a β‖ ≤
      (((2 ^ k : ℕ) : ℝ) ^ 2) * modelWeight q := by
  let n : ℕ := 2 ^ k
  by_cases hs : Squarefree q
  · have hfact (a : ℕ) : modelIntegrand n q a β =
        (model n q β ^ 2 * phase (-(n : ℝ) * β)) * conj (phase ((n : ℝ) * a / q)) := by
      unfold modelIntegrand center
      rw [phase_conj, show -(n : ℝ) * ((a : ℝ) / q + β) =
        -(n : ℝ) * β + -((n : ℝ) * a / q) by ring, phase_add, mul_assoc]
    change ‖∑ a ∈ units q, modelIntegrand n q a β‖ ≤ (n : ℝ) ^ 2 * modelWeight q
    simp only [hfact, ← mul_sum, ← map_sum]
    rw [← ramanujan]
    simp only [norm_mul, norm_pow, phase_norm, mul_one, Complex.norm_conj,
      show n = 2 ^ k from rfl, ramanujan_dyadic q k hs, modelWeight, ite_eq_left hs]
    calc
      _ ≤ (((2 ^ k : ℕ) : ℝ) / q.totient) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (model_bound hq β) 2
      _ = _ := by ring
  · simp [modelIntegrand, model, modelWeight, hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem sum_inverse_square {Q U : ℕ} (hQ : 0 < Q) :
    (∑ q ∈ Ioc Q U, 1 / (q : ℝ) ^ 2) ≤ 1 / (Q : ℝ) := by
  have hd (q : ℕ) (hq : Q < q) :
      1 / (q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) - 1) - 1 / q := by
    have hr : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have hq0 : (0 : ℝ) < q := by linarith
    have hq1 : 0 < (q : ℝ) - 1 := by linarith
    field_simp
    linarith
  have ht (u : ℕ) (hu : Q ≤ u) :
      (∑ q ∈ Ioc Q u, (1 / ((q : ℝ) - 1) - 1 / q)) = 1 / (Q : ℝ) - 1 / u := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, sum_Ioc_succ_top (by omega), ih (by omega)]
      push_cast
      ring_nf
  by_cases h : Q ≤ U
  · exact (sum_le_sum fun q hq => hd q (mem_Ioc.mp hq).1).trans
      ((ht U h).le.trans (sub_le_self _ (by positivity)))
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity

theorem model_total_bound {n k : ℕ} (hn : n = 2 ^ k) (hk : 0 < k)
    (hQ : cutoff n = k ^ 2) :
    (∑ q ∈ Ioc (cutoff n) (cap n),
      ‖∑ a ∈ units q, ∫ β in -width n q..width n q, modelIntegrand n q a β‖) ≤
      8 * (n : ℝ) / k := by
  let Q := cutoff n
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ0 : 0 < Q := by rw [show Q = cutoff n from rfl, hQ]; positivity
  calc
    _ ≤ ∑ q ∈ Ioc Q (cap n), (8 * (Q : ℝ) * n / k) * (1 / (q : ℝ) ^ 2) := by
      apply sum_le_sum
      intro q hq
      have hQq := (mem_Ioc.mp hq).1
      have hq0 : 0 < q := hQ0.trans hQq
      have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
      have hw := width_pos n q
      have hs : (k : ℝ) ≤ Real.sqrt q := by
        have hh : (k : ℝ) ^ 2 ≤ q := by exact_mod_cast
          (show k ^ 2 ≤ q by rw [← hQ]; exact hQq.le)
        simpa only [Real.sqrt_sq hk0.le] using Real.sqrt_le_sqrt hh
      rw [← intervalIntegral.integral_finsetSum (fun a _ =>
        (modelIntegrand_cont n q a).intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (n : ℝ) ^ 2 * modelWeight q)
        (fun β _ => by subst n; exact model_row_bound hq0 β)).trans ?_
      rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg hw hw), mul_comm ((n : ℝ) ^ 2 * modelWeight q)]
      calc
        _ ≤ (width n q + width n q) * ((n : ℝ) ^ 2 * (4 / ((q : ℝ) * k))) := by
          apply mul_le_mul_of_nonneg_left _ (add_nonneg hw hw)
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact (modelWeight_le hq0).trans (by gcongr)
        _ = _ := by unfold width Q; field_simp; ring
    _ = (8 * (Q : ℝ) * n / k) * ∑ q ∈ Ioc Q (cap n), 1 / (q : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ (8 * (Q : ℝ) * n / k) * (1 / (Q : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inverse_square hQ0) (by positivity)
    _ = _ := by have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
                field_simp

theorem square_error (z m : ℂ) {L : ℝ} (hL : 0 < L) :
    ‖z ^ 2 - m ^ 2‖ ≤ (1 + L ^ 4) * ‖z - m‖ ^ 2 + ‖m‖ ^ 2 / L ^ 4 := by
  have h : 2 * ‖m‖ * ‖z - m‖ ≤ L ^ 4 * ‖z - m‖ ^ 2 + ‖m‖ ^ 2 / L ^ 4 := by
    have he : (L ^ 2 * ‖z - m‖ - ‖m‖ / L ^ 2) ^ 2 =
        L ^ 4 * ‖z - m‖ ^ 2 + ‖m‖ ^ 2 / L ^ 4 - 2 * ‖m‖ * ‖z - m‖ := by
      field_simp
      ring
    linarith only [sq_nonneg (L ^ 2 * ‖z - m‖ - ‖m‖ / L ^ 2), he]
  calc
    _ = ‖(z - m) ^ 2 + 2 * m * (z - m)‖ := by congr 1; ring
    _ ≤ ‖(z - m) ^ 2‖ + ‖2 * m * (z - m)‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_pow, norm_mul, Complex.norm_ofNat]
      linarith only [h]

theorem width_le_inv {n q : ℕ} (hn : 0 < n) (hq : cutoff n < q) :
    width n q ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hh : (cutoff n : ℝ) ≤ q := by exact_mod_cast hq.le
  unfold width
  rw [div_le_div_iff₀ (mul_pos hq0 hn0) hn0, one_mul]
  gcongr

theorem row_error {n q : ℕ} (hn : 256 ≤ n) (hL : 1 ≤ Real.log (n : ℝ))
    (hq : q ∈ Ioc (cutoff n) (cap n)) (hQ : (cutoff n : ℝ) ≤ 4 * Real.log (n : ℝ) ^ 2) :
    ‖(∑ a ∈ units q, ∫ β in -width n q..width n q, twist n (center q a + β)) -
      (∑ a ∈ units q, ∫ β in -width n q..width n q, modelIntegrand n q a β)‖ ≤
      32 * Real.log (n : ℝ) ^ 7 * arcError n q +
        (2 * (n : ℝ) / (q.totient : ℝ)) / Real.log (n : ℝ) ^ 4 := by
  let L := Real.log (n : ℝ)
  let B := arcError n q
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlo : lower n < upper n := by unfold lower upper; omega
  obtain ⟨hQq, hqU⟩ := mem_Ioc.mp hq
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqn := hqU.trans (cap_geometry hn).1
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := hL
  have hB0 : 0 ≤ B := by
    unfold B arcError
    exact add_nonneg (baseError_nonneg hn1 _ _) (mul_nonneg (by positivity)
      (sum_nonneg fun m _ => baseError_nonneg hn1 q m))
  let F : ℕ → ℝ → ℂ := fun a β => twist n (center q a + β)
  let G : ℕ → ℝ → ℂ := modelIntegrand n q
  have hF (a : ℕ) : Continuous (F a) := (twist_cont n).comp (continuous_const.add continuous_id)
  have hG (a : ℕ) : Continuous (G a) := modelIntegrand_cont n q a
  change ‖(∑ a ∈ units q, ∫ β in -width n q..width n q, F a β) -
      (∑ a ∈ units q, ∫ β in -width n q..width n q, G a β)‖ ≤
    32 * L ^ 7 * B + (2 * (n : ℝ) / (q.totient : ℝ)) / L ^ 4
  have hw := width_pos n q
  have hW := width_le_inv (by omega : 0 < n) hQq
  rw [← intervalIntegral.integral_finsetSum (fun a _ => (hF a).intervalIntegrable _ _),
    ← intervalIntegral.integral_finsetSum (fun a _ => (hG a).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub
      ((continuous_finsetSum _ fun a _ => hF a).intervalIntegrable _ _)
      ((continuous_finsetSum _ fun a _ => hG a).intervalIntegrable _ _)]
  let A := (1 + L ^ 4) * ((q : ℝ) * ((n : ℝ) * (L + 1)) * B)
  let D := ((n : ℝ) ^ 2 / q.totient) / L ^ 4
  have hpoint (β : ℝ) (hβ : β ∈ Set.uIoc (-width n q) (width n q)) :
      ‖(∑ a ∈ units q, F a β) - ∑ a ∈ units q, G a β‖ ≤ A + D := by
    rw [Set.uIoc_of_le (by linarith)] at hβ
    have haβ : |β| ≤ 1 / (n : ℝ) := (abs_le.mpr ⟨hβ.1.le, hβ.2⟩).trans hW
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a ∈ units q, ((1 + L ^ 4) * ‖wave n (center q a + β) - model n q β‖ ^ 2 +
          ‖model n q β‖ ^ 2 / L ^ 4) := by
        apply sum_le_sum
        intro a _
        dsimp [F, G, twist, modelIntegrand]
        rw [← sub_mul, norm_mul, phase_norm, mul_one]
        exact square_error _ _ hL0
      _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div]
        unfold A D
        exact add_le_add
          (mul_le_mul_of_nonneg_left (wave_error_energy hn1 hq0 hqn
            (fun _ hr => arc_error_bound hn1 hlo hr haβ)) (by positivity))
          (div_le_div_of_nonneg_right (model_energy hq0 β) (by positivity))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpoint).trans ?_
  rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg hw hw), mul_comm (A + D), mul_add]
  apply add_le_add
  · have he : (width n q + width n q) * A =
        2 * (cutoff n : ℝ) * (1 + L ^ 4) * (L + 1) * B := by
      unfold A width
      field_simp
      ring
    rw [he]
    have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
    calc
      _ ≤ 2 * (4 * L ^ 2) * (2 * L ^ 4) * (2 * L) * B := by
        gcongr <;> linarith
      _ = _ := by ring
  · calc
      _ ≤ (1 / (n : ℝ) + 1 / n) * D :=
        mul_le_mul_of_nonneg_right (add_le_add hW hW) (by unfold D; positivity)
      _ = _ := by unfold D; field_simp; ring

theorem cutoff_eq {k : ℕ} (hk : 2 ≤ k) : cutoff (2 ^ k) = k ^ 2 := by
  unfold cutoff
  congr 1
  apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
  rw [pow_succ]
  have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  omega

theorem log_dyadic (k : ℕ) : Real.log (((2 ^ k : ℕ) : ℝ)) = (k : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem log_two_lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h ⊢
  exact h

theorem dyadic_bound {k : ℕ} (hk : 2 ≤ k) (hn : 256 ≤ (2 : ℕ) ^ k)
    {C : ℝ} (hC : 0 < C)
    (hB : (∑ q ∈ Icc 1 (cap (2 ^ k)), arcError (2 ^ k) q) ≤
      C * (((2 ^ k : ℕ) : ℝ)) / (Real.log (((2 ^ k : ℕ) : ℝ))) ^ 12) :
    ‖contribution (2 ^ k)‖ ≤ (64 * C + 24) * (((2 ^ k : ℕ) : ℝ)) / (k : ℝ) := by
  let n : ℕ := 2 ^ k
  let L := Real.log (n : ℝ)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hQ := cutoff_eq hk
  change cutoff n = k ^ 2 at hQ
  have hLk : (k : ℝ) / 2 ≤ L := by
    unfold L n
    rw [log_dyadic]
    linarith only [mul_le_mul_of_nonneg_left log_two_lower hk0.le]
  have hL1 : 1 ≤ L := by
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hQ1 : 1 ≤ cutoff n := by rw [hQ]; exact one_le_pow₀ (by omega : 1 ≤ k)
  have hQbound : (cutoff n : ℝ) ≤ 4 * L ^ 2 := by
    rw [hQ, Nat.cast_pow]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ)) (show (k : ℝ) ≤ 2 * L by linarith) 2
    nlinarith only [h]
  change ‖contribution n‖ ≤ _
  by_cases hQU : cutoff n ≤ cap n
  · have hU := cap_geometry hn
    have hUn : cap n ≤ n := hU.1.trans (by unfold lower; omega)
    let s := Ioc (cutoff n) (cap n)
    have hs : s ⊆ Icc 1 (cap n) := fun q hq =>
      mem_Icc.mpr ⟨hQ1.trans (mem_Ioc.mp hq).1.le, (mem_Ioc.mp hq).2⟩
    have hBL : (∑ q ∈ s, arcError n q) ≤ C * (n : ℝ) / L ^ 12 := by
      refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans hB
      intro q _ _
      unfold arcError
      exact add_nonneg (baseError_nonneg (by omega : 1 ≤ n) _ _)
        (mul_nonneg (by positivity) (sum_nonneg fun m _ => baseError_nonneg (by omega : 1 ≤ n) q m))
    have hTL : (∑ q ∈ s, (1 : ℝ) / q.totient) ≤ 4 * L ^ 2 := by
      refine (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
        ((sum_totient_reciprocal_le (cap n)).trans ?_)
      have hh := harmonic_le_twice_log hUn hL1
      have hhn : (0 : ℝ) ≤ harmonic (cap n) := by simp [harmonic]; positivity
      calc
        _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hhn hh 2
        _ = _ := by ring
    rw [contribution_split hQ1 hQU (hQU.trans hUn) hU.2]
    let V : ℕ → ℂ := fun q => ∑ a ∈ units q,
      ∫ β in -width n q..width n q, twist n (center q a + β)
    let W : ℕ → ℂ := fun q => ∑ a ∈ units q,
      ∫ β in -width n q..width n q, modelIntegrand n q a β
    change ‖∑ q ∈ s, V q‖ ≤ (64 * C + 24) * (n : ℝ) / k
    calc
      _ ≤ ∑ q ∈ s, ‖V q‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ s, (‖V q - W q‖ + ‖W q‖) :=
        sum_le_sum fun q _ => by simpa only [sub_add_cancel] using norm_add_le (V q - W q) (W q)
      _ ≤ (32 * L ^ 7 * (C * (n : ℝ) / L ^ 12) +
          (2 * (n : ℝ) / L ^ 4) * (4 * L ^ 2)) + 8 * (n : ℝ) / k := by
        rw [sum_add_distrib]
        apply add_le_add _ (model_total_bound (n := n) rfl (by omega) hQ)
        calc
          _ ≤ ∑ q ∈ s, (32 * L ^ 7 * arcError n q +
              (2 * (n : ℝ) / L ^ 4) * (1 / (q.totient : ℝ))) := by
            apply sum_le_sum
            intro q hq
            have he : (2 * (n : ℝ) / (q.totient : ℝ)) / L ^ 4 =
                (2 * (n : ℝ) / L ^ 4) * (1 / (q.totient : ℝ)) := by ring
            rw [← he]
            exact row_error hn hL1 hq hQbound
          _ ≤ _ := by
            simp only [sum_add_distrib, ← mul_sum]
            exact add_le_add (mul_le_mul_of_nonneg_left hBL (by positivity))
              (mul_le_mul_of_nonneg_left hTL (by positivity))
      _ = (32 * C * (n : ℝ) / L ^ 5 + 8 * (n : ℝ) / L ^ 2) + 8 * (n : ℝ) / k := by
        have hLn : L ≠ 0 := by linarith
        field_simp
        ring
      _ ≤ (32 * C * (n : ℝ) / L + 8 * (n : ℝ) / L) + 8 * (n : ℝ) / k := by
        have hp2 : L ≤ L ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ L - 1 by linarith) (show 0 ≤ L by linarith)]
        have hp5 : L ≤ L ^ 5 := by
          calc
            _ = L * 1 := by ring
            _ ≤ L * L ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by linarith)
            _ = _ := by ring
        apply add_le_add_left
        exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by linarith) hp5)
          (div_le_div_of_nonneg_left (by positivity) (by linarith) hp2)
      _ ≤ (32 * C * (n : ℝ) / ((k : ℝ) / 2) + 8 * (n : ℝ) / ((k : ℝ) / 2)) + 8 * (n : ℝ) / k := by
        gcongr
      _ = _ := by ring
  · have he : (arcs n (cutoff n))ᶜ ∩ arcs n (cap n) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ha, q, a, hq1, hqU, haq, hc, ht⟩
      exact ha ⟨q, a, hq1, hqU.trans (by omega), haq, hc, ht⟩
    simp [contribution, he]
    positivity

theorem final_bound :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
      -(ε / 2 * (((2 ^ k : ℕ) : ℝ))) ≤ (contribution (2 ^ k)).re := by
  intro ε hε
  obtain ⟨C, hC, hB⟩ := arcError_sum
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (64 * C + 24) / ε)
  refine ⟨max (max 256 N) (max K 2), ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := by omega
  have hNk : k ≤ (2 : ℕ) ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hnk := dyadic_bound hk2 (by omega : 256 ≤ (2 : ℕ) ^ k) hC (hN _ (by omega))
  have hKk : (K : ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs := (div_lt_iff₀ hε).mp (hK.trans_le hKk)
  have hεN : (64 * C + 24) * (((2 ^ k : ℕ) : ℝ)) / (k : ℝ) ≤
      ε / 2 * (((2 ^ k : ℕ) : ℝ)) := by
    apply (div_le_iff₀ hk0).mpr
    have hh : 64 * C + 24 ≤ ε / 2 * (k : ℝ) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (((2 ^ k : ℕ) : ℝ)) by positivity)]
  have hre := Complex.abs_re_le_norm (contribution (2 ^ k))
  linarith only [neg_le_abs (contribution (2 ^ k)).re, hre, hnk, hεN]

end
end Conjectures.Cuts.Task8011decead7bb4bea1f4caa3_aux


open Conjectures.Cuts.Task8011decead7bb4bea1f4caa3_aux in
theorem Conjectures.Cuts.Task8011decead7bb4bea1f4caa3 :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log (↑x3 : ℝ) else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑(x3 x4) : ℝ) / ((↑x6 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x2 x5 x7) : ℂ) * x1 ((↑x7 : ℝ) * x6)) ^ (2 : ℕ) * x1 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x6 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x3 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; ∀ (x8 : ℝ),   (0 : ℝ) < x8 →     ∃ (x10 : ℕ),       ∀ x11 ≥ x10,         have x13 : ℕ := (2 : ℕ) ^ x11;         -(x8 / (2 : ℝ) * (↑x13 : ℝ)) ≤ (intervalIntegral (((x4 x13)ᶜ ∩ x7 x13).indicator (x5 x13)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re := by
  dsimp only
  intro ε hε
  obtain ⟨K, hK⟩ := final_bound ε hε
  refine ⟨K, ?_⟩
  intro k hk
  let n : ℕ := 2 ^ k
  let Z : ℝ → ℂ := fun t =>
    (∑ j ∈ Finset.range (n + 1), (((if n ≤ 3 * j ∧ 3 * j ≤ 2 * n ∧ j.Prime
      then Real.log (j : ℝ) else 0) : ℝ) : ℂ) * phase ((j : ℝ) * t)) ^ 2 *
      phase (-(n : ℝ) * t)
  change -(ε / 2 * (n : ℝ)) ≤ (intervalIntegral
    (((arcs n (cutoff n))ᶜ ∩ arcs n (cap n)).indicator Z) 0 1
    MeasureTheory.MeasureSpace.volume).re
  have hZ : Z = twist n := by
    funext t
    unfold Z twist
    rw [wave_shape n (by unfold n; positivity) t]
  rw [hZ]
  exact hK k hk
