import Goldbach.DoubleSieve4ProfileRegRank

/-! # DS4 · A2r: the innermost integral of `ds4Cont5` (copy of `DoubleSieveProfileInner/Rank`)

* `ds4Psi` on five reals through the cells and thin bits (`ds4Psi_five`), joint measurability;
* the integrand `F5`, the inner integral `inner` (over `t₅`) and its window form
  `inner y t = ∫_0^{y/T} G t` with the indicator profile `G` (`inner_eq`);
* `G = qf · hf` with `qf` constant on the rank classes (`window_sum_le`, constant `2571·1436`). -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace Ds4Reg5

open Ds4Reg

/-- `ds4RNum` on a cell tuple, over `10^8`. -/
def Phi (τ : DSTable) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  (ds4RNum τ 5 [c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2] : ℝ) / 100000000

lemma ds4Psi_five (τ : DSTable) (X : ℕ) (a b c d e : ℝ) :
    ds4Psi τ X 5 [a, b, c, d, e] =
      Phi τ (ds4CellX X a, ds4CellX X b, ds4CellX X c, ds4CellX X d, ds4CellX X e) +
        256 * (th X a + th X b + th X c + th X d + th X e) := by
  unfold ds4Psi Phi ds4RMax th
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
  congr 1
  push_cast
  split_ifs <;> simp_all

/-- Cells of a five-tuple. -/
def cells5 (X : ℕ) (p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (ds4CellX X p.1.1.1.1, ds4CellX X p.1.1.1.2, ds4CellX X p.1.1.2, ds4CellX X p.1.2,
    ds4CellX X p.2)

lemma measurable_cells5 (X : ℕ) : Measurable (cells5 X) := by
  have hc := measurable_cellX X
  unfold cells5
  exact (hc.comp measurable_fst.fst.fst.fst).prodMk ((hc.comp measurable_fst.fst.fst.snd).prodMk
    ((hc.comp measurable_fst.fst.snd).prodMk ((hc.comp measurable_fst.snd).prodMk
      (hc.comp measurable_snd))))

lemma measurable_Phi (τ : DSTable) : Measurable (Phi τ) := Measurable.of_discrete

/-- Joint measurability of `ds4Psi` on five real factors. -/
lemma measurable_ds4Psi5 (τ : DSTable) (X : ℕ) :
    Measurable (fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      ds4Psi τ X 5 [p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2]) := by
  have e : (fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      ds4Psi τ X 5 [p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2]) = fun p =>
      Phi τ (cells5 X p) + 256 * (th X p.1.1.1.1 + th X p.1.1.1.2 + th X p.1.1.2 +
        th X p.1.2 + th X p.2) := by
    funext p
    rw [ds4Psi_five]
    rfl
  rw [e]
  have ht := measurable_th X
  refine ((measurable_Phi τ).comp (measurable_cells5 X)).add (measurable_const.mul ?_)
  exact ((((ht.comp measurable_fst.fst.fst.fst).add (ht.comp measurable_fst.fst.fst.snd)).add
    (ht.comp measurable_fst.fst.snd)).add (ht.comp measurable_fst.snd)).add (ht.comp measurable_snd)

/-- One-variable measurability in the last factor. -/
lemma measurable_ds4Psi_last (τ : DSTable) (X : ℕ) (a b c d : ℝ) :
    Measurable (fun u : ℝ => ds4Psi τ X 5 [a, b, c, d, u]) := by
  simp only [ds4Psi_five]
  have ht := measurable_th X
  refine Measurable.add ?_ (measurable_const.mul (measurable_const.add (ht.comp measurable_id)))
  exact (measurable_Phi τ).comp (measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.prodMk (measurable_cellX X)))))

/-! ### The integrand and the inner integral -/

/-- The integrand of `ds4Cont5`. -/
def F5 (τ : DSTable) (X : ℕ) (y t₁ t₂ t₃ t₄ t₅ : ℝ) : ℝ :=
  if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
    ds4Psi τ X 5 [t₁, t₂, t₃, t₄, t₅] /
      (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0

/-- Inner integral over `t₅`. -/
def inner (τ : DSTable) (X : ℕ) (y t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  ∫ t₅ in zR2 X..x X, F5 τ X y t₁ t₂ t₃ t₄ t₅

lemma ds4Cont5_eq (τ : DSTable) (X : ℕ) (y : ℝ) :
    ds4Cont5 τ X y = DsA1.N4 (zR2 X) (x X) (inner τ X y) := rfl

/-- The profile of the inner variable, with the `[Z, x]` cut. -/
def G (τ : DSTable) (X : ℕ) (t₁ t₂ t₃ t₄ : ℝ) : ℝ → ℝ :=
  (Ioc (zR2 X) (x X)).indicator fun u => ds4Psi τ X 5 [t₁, t₂, t₃, t₄, u] /
    (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log u)

/-- Product of four logarithms. -/
def P4 (t₁ t₂ t₃ t₄ : ℝ) : ℝ := Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄

lemma measurable_G (τ : DSTable) (X : ℕ) (t₁ t₂ t₃ t₄ : ℝ) : Measurable (G τ X t₁ t₂ t₃ t₄) := by
  unfold G
  refine Measurable.indicator ?_ measurableSet_Ioc
  exact (measurable_ds4Psi_last τ X t₁ t₂ t₃ t₄).div (measurable_const.mul Real.measurable_log)

lemma P4_ge {X : ℕ} (hZ : 2 ≤ zR2 X) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂)
    (h₃ : zR2 X ≤ t₃) (h₄ : zR2 X ≤ t₄) : Real.log (zR2 X) ^ 4 ≤ P4 t₁ t₂ t₃ t₄ := by
  have l := logZ_pos hZ
  have a1 := log_ge hZ h₁
  have a2 := log_ge hZ h₂
  have a3 := log_ge hZ h₃
  have a4 := log_ge hZ h₄
  have b1 : 0 ≤ Real.log t₁ := l.le.trans a1
  have b2 : 0 ≤ Real.log t₂ := l.le.trans a2
  have b3 : 0 ≤ Real.log t₃ := l.le.trans a3
  unfold P4
  calc Real.log (zR2 X) ^ 4 = Real.log (zR2 X) * Real.log (zR2 X) * Real.log (zR2 X) *
        Real.log (zR2 X) := by ring
    _ ≤ _ := by gcongr

lemma P4_pos {X : ℕ} (hZ : 2 ≤ zR2 X) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂)
    (h₃ : zR2 X ≤ t₃) (h₄ : zR2 X ≤ t₄) : 0 < P4 t₁ t₂ t₃ t₄ :=
  (pow_pos (logZ_pos hZ) 4).trans_le (P4_ge hZ h₁ h₂ h₃ h₄)

/-- `0 ≤ G ≤ 1436 / (P4 log Z)` on the box. -/
lemma G_nonneg (τ : DSTable) {X : ℕ} (hZ : 2 ≤ zR2 X) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁)
    (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃) (h₄ : zR2 X ≤ t₄) (u : ℝ) :
    0 ≤ G τ X t₁ t₂ t₃ t₄ u := by
  unfold G
  by_cases hu : u ∈ Ioc (zR2 X) (x X)
  · rw [indicator_of_mem hu]
    have hP := P4_pos hZ h₁ h₂ h₃ h₄
    have hl := (logZ_pos hZ).trans_le (log_ge hZ hu.1.le)
    have := ds4Psi_nonneg τ X 5 [t₁, t₂, t₃, t₄, u]
    unfold P4 at hP
    positivity
  · rw [indicator_of_notMem hu]

lemma G_le {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃) (h₄ : zR2 X ≤ t₄) (u : ℝ) :
    G τ X t₁ t₂ t₃ t₄ u ≤ 1436 / (P4 t₁ t₂ t₃ t₄ * Real.log (zR2 X)) := by
  have hP := P4_pos hZ h₁ h₂ h₃ h₄
  have hl0 := logZ_pos hZ
  unfold G
  by_cases hu : u ∈ Ioc (zR2 X) (x X)
  · rw [indicator_of_mem hu]
    have hl := log_ge hZ hu.1.le
    have h0 := ds4Psi_nonneg τ X 5 [t₁, t₂, t₃, t₄, u]
    have h1 := ds4Psi_le5 hτ X [t₁, t₂, t₃, t₄, u] rfl
    change _ / (P4 t₁ t₂ t₃ t₄ * Real.log u) ≤ _
    have hlu := hl0.trans_le hl
    calc _ ≤ 1436 / (P4 t₁ t₂ t₃ t₄ * Real.log u) := by gcongr
      _ ≤ _ := by gcongr
  · rw [indicator_of_notMem hu]
    positivity

/-- The inner integral is a window integral of `G`. -/
lemma inner_eq (τ : DSTable) {X : ℕ} (hZ : 2 ≤ zR2 X) (hZx : zR2 X ≤ x X) {y : ℝ} (hy : 0 ≤ y)
    {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃) (h₄ : zR2 X ≤ t₄) :
    inner τ X y t₁ t₂ t₃ t₄ = ∫ u in (0 : ℝ)..y / (t₁ * t₂ * t₃ * t₄), G τ X t₁ t₂ t₃ t₄ u := by
  have hT : 0 < t₁ * t₂ * t₃ * t₄ := by
    have := zR2 X
    have a : 0 < t₁ := by linarith
    have b : 0 < t₂ := by linarith
    have c : 0 < t₃ := by linarith
    have d : 0 < t₄ := by linarith
    positivity
  set c := y / (t₁ * t₂ * t₃ * t₄) with hc
  have hc0 : 0 ≤ c := div_nonneg hy hT.le
  unfold inner
  rw [intervalIntegral.integral_of_le hZx, intervalIntegral.integral_of_le hc0]
  have h1 : ∫ u in Ioc (zR2 X) (x X), F5 τ X y t₁ t₂ t₃ t₄ u =
      ∫ u in Ioc (zR2 X) (x X), (Iic c).indicator (G τ X t₁ t₂ t₃ t₄) u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hiff : t₁ * t₂ * t₃ * t₄ * u ≤ y ↔ u ∈ Iic c := by
      rw [Set.mem_Iic, hc, le_div_iff₀ hT, mul_comm]
    unfold F5 G
    by_cases h : t₁ * t₂ * t₃ * t₄ * u ≤ y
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
def qf (τ : DSTable) (X : ℕ) (t₁ t₂ t₃ t₄ : ℝ) : ℝ → ℝ :=
  (Ioc (zR2 X) (x X)).indicator fun u => ds4Psi τ X 5 [t₁, t₂, t₃, t₄, u] / P4 t₁ t₂ t₃ t₄

lemma G_eq_qh (τ : DSTable) (X : ℕ) (t₁ t₂ t₃ t₄ u : ℝ) :
    G τ X t₁ t₂ t₃ t₄ u = qf τ X t₁ t₂ t₃ t₄ u * hf X u := by
  unfold G qf hf
  by_cases hu : u ∈ Ioc (zR2 X) (x X)
  · rw [indicator_of_mem hu, indicator_of_mem hu, max_eq_left hu.1.le]
    unfold P4
    ring
  · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]

lemma qf_of_rk (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 0 < zR2 X) (hZx : zR2 X ≤ x X)
    (t₁ t₂ t₃ t₄ : ℝ) {u v : ℝ} (h : rk X u = rk X v) :
    qf τ X t₁ t₂ t₃ t₄ u = qf τ X t₁ t₂ t₃ t₄ v := by
  unfold qf
  by_cases hu : u ∈ Ioc (zR2 X) (x X)
  · have ku := rk_mid hx hZ hu.1 hu.2
    by_cases hv : v ∈ Ioc (zR2 X) (x X)
    · rw [indicator_of_mem hu, indicator_of_mem hv]
      obtain ⟨hc, ht⟩ := rk_eq_mid hu hv h
      rw [ds4Psi_five, ds4Psi_five, hc, ht]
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

lemma qf_abs_le {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hZ : 2 ≤ zR2 X) {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃) (h₄ : zR2 X ≤ t₄) (u : ℝ) :
    |qf τ X t₁ t₂ t₃ t₄ u| ≤ 1436 / P4 t₁ t₂ t₃ t₄ := by
  have hP := P4_pos hZ h₁ h₂ h₃ h₄
  unfold qf
  by_cases hu : u ∈ Ioc (zR2 X) (x X)
  · rw [indicator_of_mem hu, abs_of_nonneg (div_nonneg (ds4Psi_nonneg τ X 5 _) hP.le)]
    exact div_le_div_of_nonneg_right (ds4Psi_le5 hτ X _ rfl) hP.le
  · rw [indicator_of_notMem hu, abs_zero]
    positivity

/-- Window variation of `G`. -/
lemma window_sum_le {τ : DSTable} (hτ : ds4TableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR2 X)
    (hZx : zR2 X ≤ x X) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR2 X ≤ t₁) (h₂ : zR2 X ≤ t₂) (h₃ : zR2 X ≤ t₃)
    (h₄ : zR2 X ≤ t₄) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ n ∈ range N, |(∫ u in ((n : ℝ) + 1) * δ..((n : ℝ) + 2) * δ, G τ X t₁ t₂ t₃ t₄ u) -
      ∫ u in (n : ℝ) * δ..((n : ℝ) + 1) * δ, G τ X t₁ t₂ t₃ t₄ u| ≤
      δ * (2571 * 1436 / (P4 t₁ t₂ t₃ t₄ * Real.log (zR2 X))) := by
  have hP := P4_pos hZ h₁ h₂ h₃ h₄
  have hZ0 : 0 < zR2 X := by linarith
  have hl := logZ_pos hZ
  have e : ∀ u, G τ X t₁ t₂ t₃ t₄ u = qf τ X t₁ t₂ t₃ t₄ u * hf X u := G_eq_qh τ X t₁ t₂ t₃ t₄
  have e' : G τ X t₁ t₂ t₃ t₄ = fun u => qf τ X t₁ t₂ t₃ t₄ u * hf X u := funext e
  have hmeas : Measurable (fun u => qf τ X t₁ t₂ t₃ t₄ u * hf X u) := by
    rw [← e']; exact measurable_G τ X t₁ t₂ t₃ t₄
  simp only [e]
  have := window_sum_gen hx hZ (q := qf τ X t₁ t₂ t₃ t₄) (M := 1436 / P4 t₁ t₂ t₃ t₄)
    (fun u v huv => qf_of_rk τ hx hZ0 hZx t₁ t₂ t₃ t₄ huv) (qf_abs_le hτ hZ h₁ h₂ h₃ h₄) hmeas hδ N
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

end Ds4Reg5

end

end Goldbach
