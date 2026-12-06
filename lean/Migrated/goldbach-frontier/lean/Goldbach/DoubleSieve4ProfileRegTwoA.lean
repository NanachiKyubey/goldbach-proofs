import Goldbach.DoubleSieve4ProfileRegRank

/-! # DS4 · A2r: the innermost integral of `ds4Cont2` (two-fold twin of `RegFiveA`)

* `ds4Psi` on two reals through the cells and thin bits (`ds4Psi_two`), joint measurability;
* the integrand `F2`, the inner integral `inner` (over `t₂`) and its window form
  `inner y t = ∫_0^{y/t} G t` with the indicator profile `G` (`inner_eq`);
* `G = qf · hf` with `qf` constant on the rank classes (`window_sum_le`, constant `2571·528`). -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace Ds4Reg2

open Ds4Reg

/-- `ds4RNum` on a cell pair, over `10^8`. -/
def Phi (τ : DSTable) (c : ℕ × ℕ) : ℝ := (ds4RNum τ 2 [c.1, c.2] : ℝ) / 100000000

lemma ds4Psi_two (τ : DSTable) (X : ℕ) (a b : ℝ) :
    ds4Psi τ X 2 [a, b] = Phi τ (ds4CellX X a, ds4CellX X b) + 256 * (th X a + th X b) := by
  unfold ds4Psi Phi ds4RMax th
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
  congr 1
  push_cast
  split_ifs <;> simp_all

lemma measurable_Phi (τ : DSTable) : Measurable (Phi τ) := Measurable.of_discrete

/-- Joint measurability of `ds4Psi` on two real factors. -/
lemma measurable_ds4Psi2 (τ : DSTable) (X : ℕ) :
    Measurable (fun p : ℝ × ℝ => ds4Psi τ X 2 [p.1, p.2]) := by
  have e : (fun p : ℝ × ℝ => ds4Psi τ X 2 [p.1, p.2]) = fun p =>
      Phi τ (ds4CellX X p.1, ds4CellX X p.2) + 256 * (th X p.1 + th X p.2) := by
    funext p
    rw [ds4Psi_two]
  rw [e]
  have ht := measurable_th X
  have hc := measurable_cellX X
  refine ((measurable_Phi τ).comp ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd))).add
    (measurable_const.mul ?_)
  exact (ht.comp measurable_fst).add (ht.comp measurable_snd)

/-- One-variable measurability in the last factor. -/
lemma measurable_ds4Psi_last (τ : DSTable) (X : ℕ) (a : ℝ) :
    Measurable (fun u : ℝ => ds4Psi τ X 2 [a, u]) := by
  simp only [ds4Psi_two]
  have ht := measurable_th X
  refine Measurable.add ?_ (measurable_const.mul (measurable_const.add (ht.comp measurable_id)))
  exact (measurable_Phi τ).comp (measurable_const.prodMk (measurable_cellX X))

/-! ### The integrand and the inner integral -/

/-- The integrand of `ds4Cont2`. -/
def F2 (τ : DSTable) (X : ℕ) (y t₁ t₂ : ℝ) : ℝ :=
  if t₁ * t₂ ≤ y then ds4Psi τ X 2 [t₁, t₂] / (Real.log t₁ * Real.log t₂) else 0

/-- Inner integral over `t₂`. -/
def inner (τ : DSTable) (X : ℕ) (y t₁ : ℝ) : ℝ := ∫ t₂ in zR2 X..x X, F2 τ X y t₁ t₂

lemma ds4Cont2_eq (τ : DSTable) (X : ℕ) (y : ℝ) :
    ds4Cont2 τ X y = ∫ t₁ in zR2 X..x X, inner τ X y t₁ := rfl

/-- The profile of the inner variable, with the `[Z, x]` cut. -/
def G (τ : DSTable) (X : ℕ) (t₁ : ℝ) : ℝ → ℝ :=
  (Ioc (zR2 X) (x X)).indicator fun u => ds4Psi τ X 2 [t₁, u] / (Real.log t₁ * Real.log u)

lemma measurable_G (τ : DSTable) (X : ℕ) (t₁ : ℝ) : Measurable (G τ X t₁) := by
  unfold G
  refine Measurable.indicator ?_ measurableSet_Ioc
  exact (measurable_ds4Psi_last τ X t₁).div (measurable_const.mul Real.measurable_log)

lemma logt_pos {X : ℕ} (hZ : 2 ≤ zR2 X) {t : ℝ} (ht : zR2 X ≤ t) : 0 < Real.log t :=
  (logZ_pos hZ).trans_le (log_ge hZ ht)

/-- `0 ≤ G ≤ 528 / (log t₁ · log Z)` on the box. -/
lemma G_nonneg (τ : DSTable) {X : ℕ} (hZ : 2 ≤ zR2 X) {t₁ : ℝ} (h₁ : zR2 X ≤ t₁) (u : ℝ) :
    0 ≤ G τ X t₁ u := by
  unfold G
  by_cases hu : u ∈ Ioc (zR2 X) (x X)
  · rw [indicator_of_mem hu]
    have hP := logt_pos hZ h₁
    have hl := logt_pos hZ hu.1.le
    have := ds4Psi_nonneg τ X 2 [t₁, u]
    positivity
  · rw [indicator_of_notMem hu]

lemma G_le {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) {t₁ : ℝ}
    (h₁ : zR2 X ≤ t₁) (u : ℝ) :
    G τ X t₁ u ≤ 528 / (Real.log t₁ * Real.log (zR2 X)) := by
  have hP := logt_pos hZ h₁
  have hl0 := logZ_pos hZ
  unfold G
  by_cases hu : u ∈ Ioc (zR2 X) (x X)
  · rw [indicator_of_mem hu]
    have hl := log_ge hZ hu.1.le
    have h0 := ds4Psi_nonneg τ X 2 [t₁, u]
    have h1 := ds4Psi_le2 hτ X [t₁, u] rfl
    have hlu := hl0.trans_le hl
    calc _ ≤ 528 / (Real.log t₁ * Real.log u) := by gcongr
      _ ≤ _ := by gcongr
  · rw [indicator_of_notMem hu]
    positivity

/-- The inner integral is a window integral of `G`. -/
lemma inner_eq (τ : DSTable) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X) {y : ℝ} (hy : 0 ≤ y)
    {t₁ : ℝ} (h₁ : zR2 X ≤ t₁) :
    inner τ X y t₁ = ∫ u in (0 : ℝ)..y / t₁, G τ X t₁ u := by
  have hT : 0 < t₁ := by
    have := zR2 X
    linarith
  set c := y / t₁ with hc
  have hc0 : 0 ≤ c := div_nonneg hy hT.le
  unfold inner
  rw [intervalIntegral.integral_of_le hZx, intervalIntegral.integral_of_le hc0]
  have h1 : ∫ u in Ioc (zR2 X) (x X), F2 τ X y t₁ u =
      ∫ u in Ioc (zR2 X) (x X), (Iic c).indicator (G τ X t₁) u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hiff : t₁ * u ≤ y ↔ u ∈ Iic c := by
      rw [Set.mem_Iic, hc, le_div_iff₀ hT, mul_comm]
    unfold F2 G
    by_cases h : t₁ * u ≤ y
    · rw [if_pos h, indicator_of_mem (hiff.mp h), indicator_of_mem hu]
    · rw [if_neg h, indicator_of_notMem (fun h' => h (hiff.mpr h'))]
  rw [h1, setIntegral_indicator measurableSet_Iic]
  unfold G
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc]
  have hset : (Ioc (zR2 X) (x X) ∩ Iic c) ∩ Ioc (zR2 X) (x X) = Ioc 0 c ∩ Ioc (zR2 X) (x X) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c'⟩, -⟩
      exact ⟨⟨by linarith, c'⟩, a, b⟩
    · rintro ⟨⟨-, c'⟩, a, b⟩
      exact ⟨⟨⟨a, b⟩, c'⟩, a, b⟩
  rw [hset]

/-! ### The rank decomposition `G = qf · hf` -/

/-- The step part of `G`. -/
def qf (τ : DSTable) (X : ℕ) (t₁ : ℝ) : ℝ → ℝ :=
  (Ioc (zR2 X) (x X)).indicator fun u => ds4Psi τ X 2 [t₁, u] / Real.log t₁

lemma G_eq_qh (τ : DSTable) (X : ℕ) (t₁ u : ℝ) : G τ X t₁ u = qf τ X t₁ u * hf X u := by
  unfold G qf hf
  by_cases hu : u ∈ Ioc (zR2 X) (x X)
  · rw [indicator_of_mem hu, indicator_of_mem hu, max_eq_left hu.1.le]
    ring
  · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]

lemma qf_of_rk (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 0 < zR2 X) (hZx : zR2 X ≤ x X)
    (t₁ : ℝ) {u v : ℝ} (h : rk X u = rk X v) : qf τ X t₁ u = qf τ X t₁ v := by
  unfold qf
  by_cases hu : u ∈ Ioc (zR2 X) (x X)
  · have ku := rk_mid hx hZ hu.1 hu.2
    by_cases hv : v ∈ Ioc (zR2 X) (x X)
    · rw [indicator_of_mem hu, indicator_of_mem hv]
      obtain ⟨hc, ht⟩ := rk_eq_mid hu hv h
      rw [ds4Psi_two, ds4Psi_two, hc, ht]
    · exfalso
      rcases not_mem_cases hv with hv | hv
      · rw [rk_bot hv] at h; omega
      · rw [rk_top hZx hv] at h; omega
  · rw [indicator_of_notMem hu]
    by_cases hv : v ∈ Ioc (zR2 X) (x X)
    · exfalso
      have kv := rk_mid hx hZ hv.1 hv.2
      rcases not_mem_cases hu with hu | hu
      · rw [rk_bot hu] at h; omega
      · rw [rk_top hZx hu] at h; omega
    · rw [indicator_of_notMem hv]

lemma qf_abs_le {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) {t₁ : ℝ}
    (h₁ : zR2 X ≤ t₁) (u : ℝ) : |qf τ X t₁ u| ≤ 528 / Real.log t₁ := by
  have hP := logt_pos hZ h₁
  unfold qf
  by_cases hu : u ∈ Ioc (zR2 X) (x X)
  · rw [indicator_of_mem hu, abs_of_nonneg (div_nonneg (ds4Psi_nonneg τ X 2 _) hP.le)]
    exact div_le_div_of_nonneg_right (ds4Psi_le2 hτ X _ rfl) hP.le
  · rw [indicator_of_notMem hu, abs_zero]
    positivity

/-- Window variation of `G`. -/
lemma window_sum_le {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR2 X)
    (hZx : zR2 X ≤ x X) {t₁ : ℝ} (h₁ : zR2 X ≤ t₁) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ n ∈ range N, |(∫ u in ((n : ℝ) + 1) * δ..((n : ℝ) + 2) * δ, G τ X t₁ u) -
      ∫ u in (n : ℝ) * δ..((n : ℝ) + 1) * δ, G τ X t₁ u| ≤
      δ * (2571 * 528 / (Real.log t₁ * Real.log (zR2 X))) := by
  have hP := logt_pos hZ h₁
  have hZ0 : 0 < zR2 X := by linarith
  have hl := logZ_pos hZ
  have e : ∀ u, G τ X t₁ u = qf τ X t₁ u * hf X u := G_eq_qh τ X t₁
  have e' : G τ X t₁ = fun u => qf τ X t₁ u * hf X u := funext e
  have hmeas : Measurable (fun u => qf τ X t₁ u * hf X u) := by
    rw [← e']; exact measurable_G τ X t₁
  simp only [e]
  have := window_sum_gen hx hZ (q := qf τ X t₁) (M := 528 / Real.log t₁)
    (fun u v huv => qf_of_rk τ hx hZ0 hZx t₁ huv) (qf_abs_le hτ hZ h₁) hmeas hδ N
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

end Ds4Reg2

end

end Goldbach
