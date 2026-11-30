import Mathlib
import Conjectures.Goldbach.RhShortIntervalLarge
import Conjectures.Cuts.Task01a82732a124f5b3221e0ead

namespace LargeWindowSubmission

section

namespace GoldbachWindow

def good (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Odd p ∧ Nat.Prime q ∧ Odd q ∧ p + q = n

def pairs (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun p =>
    Nat.Prime p ∧ Odd p ∧ Nat.Prime (n-p) ∧ Odd (n-p)

def r (n : ℕ) : ℝ := (pairs n).card

noncomputable def window (x : ℝ) : Finset ℕ := Finset.Ioc ⌊x⌋₊ ⌊x+123*(Real.log x)^2⌋₊

noncomputable def sums (x : ℝ) : Finset ℕ :=
  @Finset.filter ℕ good (Classical.decPred good) (window x)

theorem good_iff (n : ℕ) : good n ↔ (pairs n).Nonempty := by
  constructor
  · rintro ⟨p,q,hp,hop,hq,hoq,rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hop, by simpa using hq,
      by simpa using hoq⟩⟩
  · rintro ⟨p,hp⟩
    obtain ⟨h, hp, hop, hq, hoq⟩ := Finset.mem_filter.mp hp
    exact ⟨p,n-p,hp,hop,hq,hoq,by have := Finset.mem_range.mp h; omega⟩

theorem window_cauchy (x : ℝ) :
    (∑ n ∈ window x, r n)^2 ≤ ((sums x).card : ℝ) * ∑ n ∈ window x, (r n)^2 := by
  classical
  have hz (n : ℕ) (hn : ¬good n) : r n = 0 := by
    simpa [r] using Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
      (fun h => hn ((good_iff n).mpr h)))
  have hs : sums x ⊆ window x := Finset.filter_subset ..
  have heq : ∑ n ∈ sums x, r n = ∑ n ∈ window x, r n := by
    apply Finset.sum_subset hs
    intro n hn hns
    exact hz n (fun hg => hns (Finset.mem_filter.mpr ⟨hn,hg⟩))
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => (r n)^2) hs
    (fun n _ _ => sq_nonneg (r n))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (sums x) (fun _ => (1:ℝ)) r
  simp only [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [← heq]
  exact hcs.trans (mul_le_mul_of_nonneg_left hle (by positivity))

theorem frozen_of_eventual {A : ℝ} (hA : 2 ≤ A)
    (hit : ∀ x : ℝ, A ≤ x → (sums x).Nonempty)
    {k T : ℝ} (hk : 0 < k)
    (he : ∀ x : ℝ, A ≤ x → T ≤ x → k*(Real.log x)^2 ≤ ((sums x).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, A ≤ x →
      1 + ⌊c*(Real.log x)^2⌋₊ ≤ (sums x).card := by
  let M := max 2 T
  let b := 1/(1+(Real.log M)^2)
  have hb : 0 < b := by dsimp [b]; positivity
  let c := min (k/2) b
  have hc : 0 < c := lt_min (by linarith) hb
  refine ⟨c,hc,fun x hx => ?_⟩
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hgoal : c*(Real.log x)^2 < ((sums x).card : ℝ) := by
    by_cases hTx : T ≤ x
    · calc
        _ < k*(Real.log x)^2 := by
          apply mul_lt_mul_of_pos_right _ (sq_pos_of_pos hlog)
          exact lt_of_le_of_lt (min_le_left ..) (by linarith)
        _ ≤ _ := he x hx hTx
    · have hlogM := Real.log_le_log (by linarith : 0 < x)
          ((le_of_not_ge hTx).trans (le_max_right 2 T))
      have hsmall : b*(Real.log M)^2 < 1 := by
        dsimp [b]; rw [one_div_mul_eq_div]
        exact (div_lt_one (by positivity)).mpr (by linarith)
      have hcard : (1:ℝ) ≤ ((sums x).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hit x hx)
      calc
        _ ≤ b*(Real.log M)^2 := mul_le_mul (min_le_right ..)
          (pow_le_pow_left₀ hlog.le hlogM 2) (sq_nonneg _) hb.le
        _ < 1 := hsmall
        _ ≤ _ := hcard
  have hfloor := (Nat.floor_lt (mul_nonneg hc.le (sq_nonneg _))).mpr hgoal
  omega

theorem frozen_of_moments {A : ℝ} (hA : 2 ≤ A)
    (hit : ∀ x : ℝ, A ≤ x → (sums x).Nonempty)
    {a B T : ℝ} (ha : 0 < a) (hB : 0 < B)
    (first : ∀ x : ℝ, 2 ≤ x → T ≤ x → a*x ≤ ∑ n ∈ window x, r n)
    (second : ∀ x : ℝ, 2 ≤ x → T ≤ x →
      (∑ n ∈ window x, (r n)^2)*(Real.log x)^2 ≤ B*x^2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, A ≤ x →
      1 + ⌊c*(Real.log x)^2⌋₊ ≤ (sums x).card := by
  apply frozen_of_eventual hA hit (k := a^2/B) (T := T) (by positivity)
  intro x hx hT
  have hxpos : 0 < x := by linarith
  have hfirst := pow_le_pow_left₀ (mul_nonneg ha.le (by linarith)) (first x (hA.trans hx) hT) 2
  have h : (a*x)^2*(Real.log x)^2 ≤ ((sums x).card : ℝ)*(B*x^2) := calc
    _ ≤ (((sums x).card : ℝ) * ∑ n ∈ window x, (r n)^2) * (Real.log x)^2 :=
      mul_le_mul_of_nonneg_right (hfirst.trans (window_cauchy x)) (sq_nonneg _)
    _ = ((sums x).card : ℝ)*((∑ n ∈ window x, (r n)^2)*(Real.log x)^2) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (second x (hA.trans hx) hT) (by positivity)
  have hcancel : a^2*(Real.log x)^2 ≤ ((sums x).card : ℝ)*B := by
    apply le_of_mul_le_mul_right (a := x^2) _ (by positivity : 0 < x^2)
    convert h using 1 <;> ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hB]
  exact hcancel

end GoldbachWindow

end

section

open MeasureTheory Set
open scoped BigOperators Classical

namespace DensityPrimeFiber

noncomputable section

def window (P : Finset ℕ) (w : ℕ → ℝ) (δ y : ℝ) : ℝ :=
  ∑ p ∈ P, if y < p ∧ (p : ℝ) ≤ (1 + δ) * y then w p else 0

def fiber (x δ : ℝ) (p q : ℕ) : Set ℝ :=
  {y | y ∈ Icc (x / 3) (2 * x / 3) ∧
    (y < p ∧ (p : ℝ) ≤ (1 + δ) * y) ∧
    (x - y < q ∧ (q : ℝ) ≤ (1 + δ) * (x - y))}

private theorem measurable_fiber (x δ : ℝ) (p q : ℕ) :
    MeasurableSet (fiber x δ p q) := by
  unfold fiber
  exact measurableSet_Icc.inter
    (((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul measurable_id))).inter
    ((measurableSet_lt (measurable_const.sub measurable_id) measurable_const).inter
      (measurableSet_le measurable_const
        (measurable_const.mul (measurable_const.sub measurable_id)))))

private theorem fiber_subset {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (p q : ℕ) :
    fiber x δ p q ⊆ Icc ((p : ℝ) - δ * x) p := by
  rintro y ⟨hy, hp, _⟩
  have hxy : y ≤ x := by linarith [hy.2]
  have hp' : (p : ℝ) ≤ y + δ * y := by simpa [add_mul] using hp.2
  have hδxy := mul_le_mul_of_nonneg_left hxy hδ
  exact ⟨by linarith only [hp', hδxy], hp.1.le⟩

def inTarget (x δ : ℝ) (k : ℕ × ℕ) : Prop :=
  x < (k.1 : ℝ) + k.2 ∧ (k.1 : ℝ) + k.2 ≤ x + δ * x

private theorem fiber_target {x δ : ℝ} {p q : ℕ} {y : ℝ}
    (hy : y ∈ fiber x δ p q) : inTarget x δ (p, q) := by
  rcases hy with ⟨_, hp, hq⟩
  exact ⟨by linarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩

theorem integral_windows_le_count (P : Finset ℕ) (w : ℕ → ℝ)
    {x δ L : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ L) :
    (∫ y in (x / 3)..(2 * x / 3), window P w δ y * window P w δ (x - y)) ≤
      (δ * x) * L ^ 2 * (((P ×ˢ P).filter (inTarget x δ)).card : ℝ) := by
  classical
  rw [intervalIntegral.integral_of_le (by linarith : x / 3 ≤ 2 * x / 3),
    ← integral_Icc_eq_integral_Ioc]
  let D := Icc (x / 3) (2 * x / 3)
  let S := (P ×ˢ P).filter (inTarget x δ)
  let f := fun (k : ℕ × ℕ) =>
    (fiber x δ k.1 k.2).indicator (fun _ : ℝ => w k.1 * w k.2)
  have hfinite (k : ℕ × ℕ) : volume (fiber x δ k.1 k.2) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono (fiber_subset hx hδ _ _))
  have hi (k : ℕ × ℕ) : Integrable (f k) := by
    exact ((integrableOn_const (C := w k.1 * w k.2) (hfinite k)).integrable_indicator
      (measurable_fiber _ _ _ _))
  have expand (y : ℝ) :
      D.indicator (fun z => window P w δ z * window P w δ (x - z)) y =
        ∑ k ∈ S, f k y := by
    rw [show (∑ k ∈ S, f k y) = ∑ k ∈ P ×ˢ P, f k y from by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hks
      have hn : y ∉ fiber x δ k.1 k.2 := fun h =>
        hks (Finset.mem_filter.mpr ⟨hk, fiber_target h⟩)
      simp [f, hn]]
    rw [Finset.sum_product]
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy]
      unfold window
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases ha : y < p ∧ (p : ℝ) ≤ (1 + δ) * y <;>
        by_cases hb : x - y < q ∧ (q : ℝ) ≤ (1 + δ) * (x - y) <;>
        simp [f, fiber, ha, hb, hy.1, hy.2]
    · rw [Set.indicator_of_notMem hy]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      apply Finset.sum_eq_zero
      intro q hq
      have h : y ∉ fiber x δ p q := fun h => hy h.1
      simp [f, h]
  rw [← integral_indicator measurableSet_Icc, show
      (Icc (x / 3) (2 * x / 3)).indicator (fun y => window P w δ y * window P w δ (x - y)) =
        (fun y => ∑ k ∈ S, f k y) from funext expand]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  calc
    _ ≤ ∑ _k ∈ S, (δ * x) * L ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hpq := Finset.mem_product.mp (Finset.mem_filter.mp hk).1
      have hw' := mul_le_mul (hw _ hpq.1).2 (hw _ hpq.2).2 (hw _ hpq.2).1 hL
      have hvol : volume.real (fiber x δ k.1 k.2) ≤ δ * x := by
        calc
          _ ≤ volume.real (Icc ((k.1 : ℝ) - δ * x) k.1) :=
            measureReal_mono (fiber_subset hx hδ _ _) measure_Icc_lt_top.ne
          _ = _ := by simp [mul_nonneg hδ hx]
      rw [show f k = _ from rfl, integral_indicator (measurable_fiber _ _ _ _), setIntegral_const,
        smul_eq_mul]
      simpa [sq] using mul_le_mul hvol hw' (mul_nonneg (hw _ hpq.1).1 (hw _ hpq.2).1)
        (mul_nonneg hδ hx)
    _ = _ := by simp [S, mul_comm]

def oddPrimesTo (x : ℝ) : Finset ℕ := (Nat.primesLE ⌊x⌋₊).erase 2

theorem counting_variance_regular (C : ℝ → ℝ) (hC : Monotone C) (hC0 : ∀ y, 0 ≤ C y)
    {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    let F := fun y => C ((1 + δ) * y) - C y
    (∀ y ∈ Icc (x/3) (2*x/3), 0 ≤ F y) ∧
    IntervalIntegrable (fun y => (F y - δ*y)^2) volume (x/3) (2*x/3) ∧
    IntervalIntegrable (fun y => F y * F (x-y)) volume (x/3) (2*x/3) := by
  intro F
  let B := C ((1 + δ) * x)
  have hB : 0 ≤ B := hC0 _
  have hd : 0 ≤ δ*x := mul_nonneg hδ hx
  have hF (y : ℝ) (hy : y ∈ Icc (x/3) (2*x/3)) : 0 ≤ F y ∧ F y ≤ B := by
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hyx : y ≤ x := by linarith [hy.2]
    have hyb : y ≤ (1 + δ)*y := by nlinarith [mul_nonneg hδ hy0]
    exact ⟨sub_nonneg.mpr (hC hyb), (sub_le_self _ (hC0 _)).trans
        (hC (mul_le_mul_of_nonneg_left hyx (by linarith)))⟩
  have hm : Measurable F := (hC.measurable.comp
    (measurable_const.mul measurable_id)).sub hC.measurable
  have hab : x/3 ≤ 2*x/3 := by linarith
  refine ⟨fun y hy => (hF y hy).1, ?_, ?_⟩
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    apply IntegrableOn.of_bound measure_Icc_lt_top
      ((hm.sub (measurable_const.mul measurable_id)).pow_const 2).aestronglyMeasurable
      ((B + δ*x)^2)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hdy0 : 0 ≤ δ*y := mul_nonneg hδ (by linarith [hy.1])
    have hdy : δ*y ≤ δ*x := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hδ
    change (F y - δ*y)^2 ≤ (B + δ*x)^2
    exact sq_le_sq' (by linarith [(hF y hy).1]) (by linarith [(hF y hy).2])
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    apply IntegrableOn.of_bound measure_Icc_lt_top
      (hm.mul (hm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable (B * B)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hyr := hF (x-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    change ‖F y * F (x-y)‖ ≤ B * B
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF y hy).1 hyr.1)]
    exact mul_le_mul (hF y hy).2 hyr.2 hyr.1 hB

theorem psi_variance_regular {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    let F := fun y => Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y
    (∀ y ∈ Icc (x/3) (2*x/3), 0 ≤ F y) ∧
    IntervalIntegrable (fun y => (F y - δ*y)^2) volume (x/3) (2*x/3) ∧
    IntervalIntegrable (fun y => F y * F (x-y)) volume (x/3) (2*x/3) :=
  counting_variance_regular _ Chebyshev.psi_mono Chebyshev.psi_nonneg hx hδ

end
end DensityPrimeFiber

end

section

open MeasureTheory

namespace GoldbachWindow

theorem product_or_error {H a b u v : ℝ} (hH : 0 ≤ H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : H / 3 ≤ u) (hv : H / 3 ≤ v) :
    H^2 ≤ 18 * (a*b) + 9 * ((a-u)^2 + (b-v)^2) := by
  let m := H/3
  have herr (z w : ℝ) (hw : m ≤ w) : (m - min z m)^2 ≤ (z-w)^2 := by
    rcases le_total z m with h | h
    · rw [min_eq_left h, ← neg_sq (z-w), neg_sub]
      exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 2
    · simp [min_eq_right h, sq_nonneg]
  have hprod := mul_le_mul (min_le_left a m) (min_le_left b m)
    (le_min hb (show 0 ≤ m by dsimp [m]; positivity)) ha
  have hkey := sq_nonneg (m - min a m - min b m)
  have hm : 3*m = H := by dsimp [m]; ring
  nlinarith only [herr a u hu, herr b v hv, hprod, hkey, congrArg (·^2) hm]

theorem reflected_product_of_variance (F : ℝ → ℝ) {x H δ : ℝ} (hx : 0 ≤ x)
    (hd : 0 ≤ δ) (hHx : δ*x = H)
    (hF : ∀ y ∈ Set.Icc (x/3) (2*x/3), 0 ≤ F y)
    (hintE : IntervalIntegrable (fun y => (F y - δ*y)^2) volume (x/3) (2*x/3))
    (hintP : IntervalIntegrable (fun y => F y * F (x-y)) volume (x/3) (2*x/3))
    (hvar : (∫ y in x/3..2*x/3, (F y - δ*y)^2) ≤ x*H^2/81) :
    x*H^2/162 ≤ ∫ y in x/3..2*x/3, F y * F (x-y) := by
  let E := fun y => (F y - δ*y)^2
  have hleft : x - 2*x/3 = x/3 := by ring
  have hright : x - x/3 = 2*x/3 := by ring
  have hE : IntervalIntegrable E volume (x/3) (2*x/3) := hintE
  have hrE := (hE.comp_sub_left x).symm
  rw [hleft, hright] at hrE
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (show x/3 ≤ 2*x/3 by linarith) (intervalIntegrable_const (c := H^2))
    ((hintP.const_mul 18).add ((hE.add hrE).const_mul 9))
    (fun y (hy : y ∈ Set.Icc (x/3) (2*x/3)) => by
      have hy' : x-y ∈ Set.Icc (x/3) (2*x/3) :=
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
      apply product_or_error (hHx ▸ mul_nonneg hd hx) (hF y hy) (hF (x-y) hy')
      · nlinarith [mul_nonneg hd (sub_nonneg.mpr hy.1)]
      · nlinarith [mul_nonneg hd (sub_nonneg.mpr hy'.1)])
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hintP.const_mul 18) ((hE.add hrE).const_mul 9),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hE hrE, intervalIntegral.integral_comp_sub_left,
    hleft, hright] at hmono
  change (∫ y in x/3..2*x/3, E y) ≤ _ at hvar
  nlinarith [mul_nonneg hx (sq_nonneg H)]

end GoldbachWindow

end

section

open MeasureTheory Set
open scoped BigOperators Classical
open DensityPrimeFiber

namespace DensityPsiFiber

noncomputable section

def powersTo (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter IsPrimePow

def properPowersTo (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter (fun n => IsPrimePow n ∧ ¬n.Prime)

def targetPairs (P : Finset ℕ) (x δ : ℝ) := (P ×ˢ P).filter (inTarget x δ)

theorem window_eq_psi_sub {x y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 ≤ δ)
    (hxy : (1 + δ) * y ≤ x) :
    window (powersTo x) ArithmeticFunction.vonMangoldt δ y =
      Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y := by
  have hyb : y ≤ (1 + δ) * y := by nlinarith [mul_nonneg hδ hy]
  have hb := hy.trans hyb
  have hx := hb.trans hxy
  let A := Finset.Icc 0 ⌊(1 + δ) * y⌋₊ \ Finset.Icc 0 ⌊y⌋₊
  have hsub : Finset.Icc 0 ⌊y⌋₊ ⊆ Finset.Icc 0 ⌊(1 + δ)*y⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hyb)
  rw [window, ← Finset.sum_filter, Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc,
    ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  change _ = ∑ n ∈ A, ArithmeticFunction.vonMangoldt n
  have he : (powersTo x).filter (fun p : ℕ => y < (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ)*y) =
      A.filter IsPrimePow := by
    ext p
    simp only [powersTo, A, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Finset.mem_sdiff, Finset.mem_Icc, Nat.zero_le, true_and, Nat.le_floor_iff hx,
      Nat.le_floor_iff hy, Nat.le_floor_iff hb, not_le]
    exact ⟨fun h => ⟨⟨h.2.2, h.2.1⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1.trans hxy, h.2⟩, h.1.2, h.1.1⟩⟩
  rw [he]
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro n hn hnf
  exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun h => hnf (Finset.mem_filter.mpr ⟨hn,h⟩))

theorem integral_psi_le_power_pair_count {x δ : ℝ} (hx : 1 ≤ x)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    (∫ y in (x/3)..(2*x/3),
      (Chebyshev.psi ((1+δ)*y) - Chebyshev.psi y) *
      (Chebyshev.psi ((1+δ)*(x-y)) - Chebyshev.psi (x-y))) ≤
      (δ*x) * (Real.log x)^2 * ((targetPairs (powersTo x) x δ).card : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hw (p : ℕ) (hp : p ∈ powersTo x) :
      0 ≤ ArithmeticFunction.vonMangoldt p ∧ ArithmeticFunction.vonMangoldt p ≤ Real.log x := by
    obtain ⟨hp',hpow⟩ := Finset.mem_filter.mp hp
    have hp0 : 0 < p := hpow.pos
    have hpx : p ≤ ⌊x⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hp')
    exact ⟨ArithmeticFunction.vonMangoldt_nonneg, ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hp0) ((Nat.le_floor_iff hx0).mp hpx))⟩
  have h := integral_windows_le_count _ _ hx0 hδ (Real.log_nonneg hx) hw
  refine le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) h
  intro y hy
  rw [Set.uIcc_of_le (by linarith : x/3 ≤ 2*x/3)] at hy
  have hw' (z : ℝ) (hz : x/3 ≤ z) (hz' : z ≤ 2*x/3) :
      window (powersTo x) ArithmeticFunction.vonMangoldt δ z =
        Chebyshev.psi ((1+δ)*z) - Chebyshev.psi z := by
    refine window_eq_psi_sub (by linarith) hδ ?_
    nlinarith [mul_le_mul_of_nonneg_right hδ' (show 0 ≤ z by linarith)]
  exact congrArg₂ (· * ·) (hw' y hy.1 hy.2).symm
    (hw' (x-y) (by linarith [hy.2]) (by linarith [hy.1])).symm

private theorem pair_deletion {P Q B T : Finset ℕ} {x δ : ℝ}
    (hPQ : ∀ n ∈ P, n ∈ Q ∨ n ∈ B)
    (hT : ∀ k ∈ targetPairs P x δ, k.1 + k.2 ∈ T) :
    (targetPairs P x δ).card ≤ (targetPairs Q x δ).card + 2 * B.card * T.card := by
  let E := targetPairs P x δ
  let A := E.filter (fun k => k.1 ∈ B)
  let D := E.filter (fun k => k.2 ∈ B)
  have hA : A.card ≤ (B ×ˢ T).card := by
    apply Finset.card_le_card_of_injOn (fun k : ℕ × ℕ => (k.1, k.1+k.2))
    · intro k hk
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hk).2, hT k (Finset.mem_filter.mp hk).1⟩
    · rintro ⟨p,q⟩ hp ⟨r,s⟩ hr he
      simp at he
      obtain ⟨rfl,h⟩ := he
      simp_all
  have hD : D.card ≤ (B ×ˢ T).card := by
    apply Finset.card_le_card_of_injOn (fun k : ℕ × ℕ => (k.2, k.1+k.2))
    · intro k hk
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hk).2, hT k (Finset.mem_filter.mp hk).1⟩
    · rintro ⟨p,q⟩ hp ⟨r,s⟩ hr he
      simp at he
      obtain ⟨rfl,h⟩ := he
      simp_all
  have hs : E ⊆ (targetPairs Q x δ ∪ A) ∪ D := by
    intro k hk
    obtain ⟨hpq,ht⟩ := Finset.mem_filter.mp hk
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    rcases hPQ k.1 hp with hpQ | hpB
    · rcases hPQ k.2 hq with hqQ | hqB
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hpQ,hqQ⟩,ht⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk,hqB⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk,hpB⟩))
  have h := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  have h' := Finset.card_union_le (targetPairs Q x δ) A
  rw [Finset.card_product] at hA hD
  change E.card ≤ _
  rw [show 2 * B.card * T.card = B.card*T.card + B.card*T.card by ring]
  omega

theorem power_pairs_le_odd_pairs {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    ((targetPairs (powersTo x) x δ).card : ℝ) ≤
      (targetPairs (oddPrimesTo x) x δ).card +
        2 * ((properPowersTo x).card + 1 : ℝ) * (δ*x+1) := by
  let T := Finset.Ioc ⌊x⌋₊ ⌊x+δ*x⌋₊
  let B := insert 2 (properPowersTo x)
  have hd : 0 ≤ δ*x := mul_nonneg hδ hx
  have hPQ (n : ℕ) (hn : n ∈ powersTo x) : n ∈ oddPrimesTo x ∨ n ∈ B := by
    obtain ⟨h, hpow⟩ := Finset.mem_filter.mp hn
    by_cases hn2 : n = 2
    · exact Or.inr (Finset.mem_insert.mpr (Or.inl hn2))
    by_cases hpr : n.Prime
    · exact Or.inl (Finset.mem_erase.mpr ⟨hn2,
        Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (Finset.mem_range.mp h),hpr⟩⟩)
    · exact Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨h,hpow,hpr⟩)))
  have hT (k : ℕ × ℕ) (hk : k ∈ targetPairs (powersTo x) x δ) : k.1+k.2 ∈ T := by
    obtain ⟨hl, hu⟩ := (Finset.mem_filter.mp hk).2
    apply Finset.mem_Ioc.mpr
    constructor
    · apply (Nat.floor_lt hx).2
      simpa using hl
    · exact (Nat.le_floor_iff (by linarith)).2 (by simpa using hu)
  have hcard := pair_deletion hPQ hT
  have hTr : (T.card : ℝ) ≤ δ*x+1 := by
    simp only [T, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (show x ≤ x+δ*x by linarith))]
    linarith [Nat.floor_le (show 0 ≤ x+δ*x by linarith), Nat.lt_floor_add_one x]
  have hBr : (B.card : ℝ) ≤ (properPowersTo x).card + 1 := by
    exact_mod_cast Finset.card_insert_le 2 (properPowersTo x)
  calc
    _ ≤ (targetPairs (oddPrimesTo x) x δ).card + 2*(B.card : ℝ)*(T.card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ _ := by gcongr

theorem power_pairs_le_odd_pairs_add_percent {x δ : ℝ} (hx : 4000000 ≤ x) (hδ : 0 ≤ δ)
    (hproper : ((properPowersTo x).card : ℝ) ≤ 4 * Real.sqrt x)
    (hwidth : δ * Real.sqrt (2*x/3) ≤ 11/100000) :
    ((targetPairs (powersTo x) x δ).card : ℝ) ≤
      (targetPairs (oddPrimesTo x) x δ).card + x/100 := by
  have hx0 : 0 ≤ x := by linarith
  have hT : 0 ≤ 2*x/3 := by linarith
  have hr := Real.sq_sqrt hx0
  have hrT := Real.sq_sqrt hT
  have hlarge : 2000 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0).2 (by linarith)
  have hsr : Real.sqrt x ≤ 2 * Real.sqrt (2*x/3) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    nlinarith only [hr,hrT,hx0]
  have hdroot : δ * Real.sqrt x ≤ 1/2000 := by
    linarith [mul_le_mul_of_nonneg_left hsr hδ]
  have hcost : δ*x + 1 ≤ Real.sqrt x / 1000 := by
    have hp := mul_le_mul_of_nonneg_right hdroot (Real.sqrt_nonneg x)
    nlinarith only [hp,hr,hlarge, show δ * Real.sqrt x * Real.sqrt x = δ*x by
      rw [mul_assoc,Real.mul_self_sqrt hx0]]
  apply (power_pairs_le_odd_pairs hx0 hδ).trans
  gcongr 1
  calc
    _ ≤ 2 * (5 * Real.sqrt x) * (Real.sqrt x / 1000) := by
      apply mul_le_mul _ hcost (by positivity) (by positivity)
      linarith
    _ = x / 100 := by nlinarith only [hr]

end
end DensityPsiFiber

end

section

open MeasureTheory
open scoped Classical

namespace GoldbachWindow

theorem pair_count_le_sum {x δ : ℝ} (hx : 0 ≤ x) (hH : δ*x ≤ 123*(Real.log x)^2) :
    (((DensityPrimeFiber.oddPrimesTo x ×ˢ DensityPrimeFiber.oddPrimesTo x).filter
      (DensityPrimeFiber.inTarget x δ)).card : ℝ) ≤ ∑ n ∈ window x, r n := by
  classical
  let P := DensityPrimeFiber.oddPrimesTo x
  let S := (P ×ˢ P).filter (DensityPrimeFiber.inTarget x δ)
  let f := fun k : ℕ × ℕ => (⟨k.1+k.2,k.1⟩ : Σ _ : ℕ, ℕ)
  have hmem {p : ℕ} (hp : p ∈ P) : p.Prime ∧ Odd p := by
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
    have h := Nat.prime_of_mem_primesLE hp
    exact ⟨h,h.odd_of_ne_two hne⟩
  have hm : Set.MapsTo f (↑S) ((window x).sigma pairs) := by
    rintro ⟨p,q⟩ h
    obtain ⟨hpq, hlow,hhigh⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    have h₁ := hmem hp
    have h₂ := hmem hq
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_Ioc.mpr
      constructor
      · apply (Nat.floor_lt hx).mpr
        simpa [f] using hlow
      · apply (Nat.le_floor_iff (by positivity : 0 ≤ x+123*(Real.log x)^2)).mpr
        simpa [f] using hhigh.trans (show x+δ*x ≤ x+123*(Real.log x)^2 by linarith)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega),
        h₁.1,h₁.2,by simpa [f] using h₂.1,by simpa [f] using h₂.2⟩
  have hi : (↑S : Set (ℕ × ℕ)).InjOn f := by
    rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ he
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun k : Σ _ : ℕ, ℕ => k.2) he
    dsimp [f] at h₁ h₂
    exact Prod.ext h₂ (by dsimp; omega)
  have hcard := Finset.card_le_card_of_injOn f hm hi
  rw [Finset.card_sigma] at hcard
  change (S.card : ℝ) ≤ ∑ n ∈ window x, ((pairs n).card : ℝ)
  exact_mod_cast hcard

end GoldbachWindow

end

section

open MeasureTheory GoldbachShortInterval Chebyshev

namespace GoldbachWindow

theorem community_psi_moment : RiemannHypothesis → ∀ x : ℝ, 1100000000000000000 ≤ x →
    (∫ y in x/100..x, (psi ((1+relativeWidth x)*y) - psi y - relativeWidth x*y)^2)
      ≤ 2.54 * relativeWidth x * x^2 * (Real.log x)^2 := by
  intro hRH x hx
  obtain ⟨u,v,hul,hvl,hu,hv,hsafe,hH⟩ := exists_smoothed_contour_heights hRH
  let S := fun n => smoothedZeroCut (u n) (v n)
  let η := 1/(4*x)
  let δ := relativeWidth x
  have hx₀ : 0 < x := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1/1000 := by
    dsimp [η]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨_,hd,hδ',_,_,_⟩ := relativeWidth_bounds hx
  have hδ : 0 ≤ δ := hd.le
  have hlocal := smoothedZeroPolynomial_ae_input hRH hx hδ (by dsimp [δ]; linarith)
    hul hvl hu hv hsafe zeta_logDeriv_left_bound
    (fun y hy => (hH hη hδ (show 1 ≤ y by linarith [hy.1])).1)
    (fun y hy => (hH hη hδ (show 1 ≤ y by linarith [hy.1])).2)

  apply local_psi_moment_of_smoothed_zero_polynomials hx
    (fun n => smoothedZeroPolynomial (S n) δ η) (smoothedZeroLimit η δ)
  · exact fun n => smoothedZeroPolynomial_continuous (S n) δ η
      (fun _ hz => (mem_smoothedZeroCut.mp hz).1)
  · intro n
    apply smoothedZeroPolynomial_energy hRH (S n) _ hx hη hη'
    intro ρ hρ
    obtain ⟨hr,_,_,hz⟩ := mem_smoothedZeroCut.mp hρ
    exact ⟨by linarith,by linarith,hz⟩
  · exact hlocal

theorem community_scale {x : ℝ} (hx : 1650000000000000000 ≤ x) :
    let T := 2*x/3; let d := relativeWidth T
    0 < d ∧ d ≤ 1/2 ∧ 20*(Real.log x)^2 ≤ d*x ∧ d*x ≤ 123*(Real.log x)^2 ∧
    2.54*d*T^2*(Real.log T)^2 ≤ x*(d*x)^2/81 := by
  intro T d
  have ht : 1100000000000000000 ≤ T := by dsimp [T]; linarith
  obtain ⟨hlog,hd,hd',_⟩ := relativeWidth_bounds ht
  have hxpos : 0 < x := by linarith
  have htpos : 0 < T := by linarith
  have htID : T = 2*x/3 := rfl
  have hdt : d*T = 123/2*(Real.log T)^2 := by
    dsimp [d,relativeWidth]; field_simp
  have hdx : d*x = (369/4)*(Real.log T)^2 := by
    have hr : x = (3/2)*T := by rw [htID]; ring
    calc
      _ = (3/2)*(d*T) := by
        calc
          _ = d*((3/2)*T) := congrArg (d * ·) hr
          _ = _ := by ring
      _ = _ := by rw [hdt]; ring
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hratio : Real.log x ≤ 2*Real.log T := by
    have hsq : x ≤ T^2 := by nlinarith [mul_nonneg (show 0 ≤ T-2 by linarith) htpos.le]
    simpa [Real.log_pow] using Real.log_le_log hxpos hsq
  have hle := Real.log_le_log htpos (show T ≤ x by dsimp [T]; linarith)
  refine ⟨hd,by change relativeWidth T ≤ _; linarith,?_,?_,?_⟩
  · rw [hdx]
    nlinarith [pow_le_pow_left₀ hxlog hratio 2, sq_nonneg (Real.log T)]
  · rw [hdx]
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ Real.log T) hle 2, sq_nonneg (Real.log x)]
  · calc
      _ = (2.54*4/(9*(369/4))) * x*(d*x)^2 := by
        rw [htID] at *
        linear_combination -(2.54*4/(9*(369/4))*x*(d*x)) * hdx
      _ ≤ _ := by nlinarith [mul_nonneg hxpos.le (sq_nonneg (d*x))]

theorem rh_middle_psi_variance (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 1650000000000000000 ≤ x) :
    let d := relativeWidth (2*x/3)
    (∫ y in x/3..2*x/3, (psi ((1+d)*y)-psi y-d*y)^2) ≤ x*(d*x)^2/81 := by
  intro d
  let T := 2*x/3
  have ht : 1100000000000000000 ≤ T := by dsimp [T]; linarith
  have hfull := community_psi_moment hRH T ht
  have hsub := intervalIntegral.integral_mono_interval
    (show T/100 ≤ x/3 by dsimp [T]; linarith) (show x/3 ≤ T by dsimp [T]; linarith)
    (le_refl T) (Filter.Eventually.of_forall (fun y => sq_nonneg (psi ((1+d)*y)-psi y-d*y)))
    (psi_increment_sq_intervalIntegrable d (T/100) T)
  exact hsub.trans (hfull.trans (community_scale hx).2.2.2.2)

end GoldbachWindow

end

section

open MeasureTheory Chebyshev GoldbachShortInterval

namespace GoldbachWindow

theorem rh_first_moment (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 1650000000000000000 ≤ x) : x/10 ≤ ∑ n ∈ window x, r n := by
  let T := 2*x/3
  let d := relativeWidth T
  have ht : 1100000000000000000 ≤ T := by dsimp [T]; linarith
  obtain ⟨hd, hd', hlo, hhi, _⟩ := community_scale hx
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hlog := Real.log_pos (by linarith : 1 < x)
  have hreg := DensityPrimeFiber.psi_variance_regular hx0 hd.le
  have hprod := reflected_product_of_variance _ hx0 hd.le rfl hreg.1 hreg.2.1 hreg.2.2
    (rh_middle_psi_variance hRH hx)
  have hf := DensityPsiFiber.integral_psi_le_power_pair_count (by linarith : 1 ≤ x) hd.le hd'
  have hmass := hprod.trans hf
  let R := ((DensityPsiFiber.targetPairs (DensityPsiFiber.powersTo x) x d).card : ℝ)
  change x*(d*x)^2/162 ≤ (d*x)*(Real.log x)^2*R at hmass
  have hdx : 0 < d*x := mul_pos hd hxpos
  have hmass' : x*(d*x)/162 ≤ (Real.log x)^2*R := by
    apply le_of_mul_le_mul_left (a := d*x) _ hdx
    convert hmass using 1 <;> ring
  have hcount : (20/162)*x ≤ R := by
    apply le_of_mul_le_mul_left (a := (Real.log x)^2) _ (sq_pos_of_pos hlog)
    apply le_trans _ hmass'
    change 20*(Real.log x)^2 ≤ d*x at hlo
    nlinarith only [mul_le_mul_of_nonneg_left hlo hx0]
  have hclear := DensityPsiFiber.power_pairs_le_odd_pairs_add_percent
    (by linarith : 4000000 ≤ x) hd.le (card_properPrimePowersLE hx0)
    (relativeWidth_bounds ht).2.2.2.1
  have hcount' := hcount.trans hclear
  have hsum := pair_count_le_sum hx0 hhi
  change ((DensityPsiFiber.targetPairs (DensityPrimeFiber.oddPrimesTo x) x d).card : ℝ) ≤ _ at hsum
  linarith

end GoldbachWindow

end

namespace DensityDivisorMoment

noncomputable abbrev singularFactor := LogSquareWindow.singularWeight

theorem eventually_window_square_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+123*(Real.log x)^2⌋₊, singularFactor n^2) ≤ C*(Real.log x)^2 := by
  refine ⟨Real.exp 36*1025, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  exact LogSquareWindow.mean_singular x hx

end DensityDivisorMoment

section

open scoped BigOperators

namespace GoldbachWindow

private theorem zero_of_not_even {n : ℕ} (hn : ¬ Even n) : r n = 0 := by
  have hempty : ¬(pairs n).Nonempty := by
    intro hpairs
    obtain ⟨p, q, _, hop, _, hoq, rfl⟩ := (good_iff n).mpr hpairs
    exact hn (Odd.add_odd hop hoq)
  simp [r, Finset.not_nonempty_iff_eq_empty.mp hempty]

private theorem factor_nonneg (n : ℕ) : 0 ≤ DensityDivisorMoment.singularFactor n := by
  apply Finset.prod_nonneg
  intro p hp
  have hh : 2 < p := (Finset.mem_filter.mp hp).2
  have hz : (0 : ℝ) < p - 2 := sub_pos.mpr (by exact_mod_cast hh)
  positivity

theorem second_moment_of_pointwise_sieve {K : ℝ} (hK : 0 < K)
    (hsieve : ∀ᶠ n : ℕ in Filter.atTop, Even n →
      r n * (Real.log n)^2 ≤ K * n * DensityDivisorMoment.singularFactor n) :
    ∃ B T : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x → T ≤ x →
      (∑ n ∈ window x, (r n)^2)*(Real.log x)^2 ≤ B*x^2 := by
  classical
  obtain ⟨C,hC,he⟩ := DensityDivisorMoment.eventually_window_square_moment
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hsieve
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp he
  refine ⟨(493*K)^2*C, max T (N : ℝ), by positivity, ?_⟩
  intro x hx hTx
  have hxpos : 0 < x := by linarith
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlocal : ∑ n ∈ window x, DensityDivisorMoment.singularFactor n ^ 2
      ≤ C * (Real.log x)^2 := hT x ((le_max_left ..).trans hTx)
  have hlogbound : (Real.log x)^2 ≤ 4*x := by
    have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hxpos)
    rw [Real.log_sqrt hxpos.le] at ht
    have h0 : Real.log x ≤ 2 * Real.sqrt x := by linarith
    have hp := pow_le_pow_left₀ hxlog.le h0 2
    nlinarith [Real.sq_sqrt hxpos.le]
  have hpoint (n : ℕ) (hn : n ∈ window x) :
      (r n)^2*((Real.log x)^2)^2 ≤ (493*K*x)^2 * DensityDivisorMoment.singularFactor n ^ 2 := by
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hn
    have hxn : x < n := Nat.lt_of_floor_lt hl
    have hnR : (n : ℝ) ≤ 493*x := by
      have htop : (n : ℝ) ≤ x+123*(Real.log x)^2 :=
        (show (n : ℝ) ≤ ⌊x+123*(Real.log x)^2⌋₊ by exact_mod_cast hr).trans
          (Nat.floor_le (by positivity))
      linarith
    have hNn : N ≤ n := by
      exact_mod_cast ((le_max_right T (N : ℝ)).trans hTx).trans hxn.le
    have hr0 : 0 ≤ r n := by unfold r; positivity
    have hf0 := factor_nonneg n
    by_cases hev : Even n
    · have hll := pow_le_pow_left₀ hxlog.le (Real.log_le_log hxpos hxn.le) 2
      have hs : r n * (Real.log x)^2 ≤ (493*K*x) * DensityDivisorMoment.singularFactor n := calc
        _ ≤ r n * (Real.log n)^2 := mul_le_mul_of_nonneg_left hll hr0
        _ ≤ _ := (hN n hNn hev).trans (mul_le_mul_of_nonneg_right
          (by nlinarith [mul_le_mul_of_nonneg_left hnR hK.le]) hf0)
      simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hr0 (sq_nonneg _)) hs 2
    · simp only [zero_of_not_even hev, zero_pow (by decide : 2 ≠ 0), zero_mul]
      positivity
  have hsum := Finset.sum_le_sum hpoint
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hm := hsum.trans (mul_le_mul_of_nonneg_left hlocal (sq_nonneg _))
  apply le_of_mul_le_mul_right (a := (Real.log x)^2) _ (sq_pos_of_pos hxlog)
  convert hm using 1 <;> ring

end GoldbachWindow

end

section

namespace GoldbachWindow

theorem ordered_sieve_eventual : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in Filter.atTop, Even n →
      r n * (Real.log n)^2 ≤ K * n * DensityDivisorMoment.singularFactor n := by
  obtain ⟨K,hK,X,hX⟩ := CentralSelberg.whole_pair_bound
  refine ⟨K,hK,Filter.eventually_atTop.mpr ⟨X,?_⟩⟩
  intro n hXn hn
  have hsub : pairs n ⊆ OAI.Problem337.PrimePairSieve.primePairs n := by
    intro p hp
    obtain ⟨_,hp,_,hq,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le,by have := hq.one_le; omega⟩,hp,hq⟩
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hsub)) (sq_nonneg (Real.log n))).trans (hX n hXn hn)

end GoldbachWindow

end

section

namespace GoldbachWindow

private theorem large_hit (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 1100000000000000000 ≤ x) : (sums x).Nonempty := by
  classical
  obtain ⟨p,q,hp,hq,hop,hoq,hlo,hhi⟩ := Conjectures.Goldbach.RhShortIntervalLarge hRH x hx
  exact ⟨p+q,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
    ⟨(Nat.floor_lt (by linarith : 0 ≤ x)).mpr hlo,
     (Nat.le_floor_iff (by nlinarith [sq_nonneg (Real.log x)] : 0 ≤ x+123*(Real.log x)^2)).mpr hhi⟩,
    p,q,hp,hop,hq,hoq,rfl⟩⟩

private theorem density_above (hRH : RiemannHypothesis) {A : ℝ} (hA : 2 ≤ A)
    (hit : ∀ x : ℝ, A ≤ x → (sums x).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, A ≤ x → 1 + ⌊c*(Real.log x)^2⌋₊ ≤ (sums x).card := by
  obtain ⟨K,hK,hS⟩ := ordered_sieve_eventual
  obtain ⟨B,T,hB,h₂⟩ := second_moment_of_pointwise_sieve hK hS
  apply frozen_of_moments hA hit (a := 1/10) (B := B) (T := max 1650000000000000000 T)
    (by norm_num) hB
  · intro x _ hx
    simpa [div_eq_inv_mul] using rh_first_moment hRH ((le_max_left ..).trans hx)
  · exact fun x hx hT => h₂ x hx ((le_max_right ..).trans hT)

theorem rh_log_square_density_large (hRH : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1100000000000000000 ≤ x →
      1 + ⌊c*(Real.log x)^2⌋₊ ≤ (sums x).card :=
  density_above hRH (by norm_num) (fun _ hx => large_hit hRH hx)

end GoldbachWindow

end

end LargeWindowSubmission

open LargeWindowSubmission.GoldbachWindow

theorem Conjectures.Cuts.Task0c19fb0ae51c94c6eb54f174 (hRH : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1100000000000000000 ≤ x →
      1 + ⌊c*(Real.log x)^2⌋₊ ≤ ((Finset.Ioc ⌊x⌋₊ ⌊x+123*(Real.log x)^2⌋₊).filter
        (fun m => 0 < ((Finset.range (m+1)).filter
          (fun p => Nat.Prime p ∧ Odd p ∧ Nat.Prime (m-p) ∧ Odd (m-p))).card)).card := by
  classical
  obtain ⟨c,hc,h⟩ := rh_log_square_density_large hRH
  refine ⟨c,hc,fun x hx => ?_⟩
  apply (h x hx).trans
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hw,hgood⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hw, Finset.card_pos.mpr ((good_iff n).mp hgood)⟩
