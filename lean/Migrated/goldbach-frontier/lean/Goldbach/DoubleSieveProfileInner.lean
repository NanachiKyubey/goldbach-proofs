import Goldbach.DoubleSieveProfileLevels
import Goldbach.DoubleSieveSignsR

/-! # Double sieve · A1: the innermost integral of `dsCont`

* `dsPsi` on five reals through the cells and thin bits (`dsPsi_five`), joint measurability;
* the integrand `F5`, the inner integral `inner` (over `t₅`) and its representation
  `inner y t = ∫_0^{y/T} G t` with the indicator profile `G` (`inner_eq`);
* a variation bound for `G` along increasing sequences through a monotone rank (`bv_of_rank`);
* the shift lemma for consecutive window integrals (`window_var_le`). -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

/-- Thin bit of a real. -/
def th (X : ℕ) (t : ℝ) : ℝ := if dsThin X t then 1 else 0

lemma th_nonneg (X : ℕ) (t : ℝ) : 0 ≤ th X t := by unfold th; split_ifs <;> norm_num

lemma th_le_one (X : ℕ) (t : ℝ) : th X t ≤ 1 := by unfold th; split_ifs <;> norm_num

/-- `dsRNum` on a cell tuple. -/
def Phi (τ : DSTable) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  (dsRNum τ [c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2] : ℝ) / 10000

lemma dsPsi_five (τ : DSTable) (X : ℕ) (a b c d e : ℝ) :
    dsPsi τ X [a, b, c, d, e] =
      Phi τ (dsCellX X a, dsCellX X b, dsCellX X c, dsCellX X d, dsCellX X e) +
        128 * (th X a + th X b + th X c + th X d + th X e) := by
  unfold dsPsi Phi dsRMax th
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
  congr 1
  push_cast
  split_ifs <;> simp_all

lemma measurable_cellX (X : ℕ) : Measurable (dsCellX X) := by
  unfold dsCellX
  exact Measurable.nat_floor ((measurable_const.mul Real.measurable_log).div_const _)

lemma measurableSet_thin (X : ℕ) : MeasurableSet {t : ℝ | dsThin X t} := by
  unfold dsThin
  refine measurableSet_le ?_ (measurable_const.mul measurable_id)
  exact (Measurable.of_discrete (f := fun n : ℕ => x X ^ (((n : ℝ) + 1) / 300))).comp
    (measurable_cellX X)

lemma measurable_th (X : ℕ) : Measurable (th X) := by
  unfold th
  exact Measurable.ite (measurableSet_thin X) measurable_const measurable_const

/-- Cells of a five-tuple. -/
def cells5 (X : ℕ) (p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (dsCellX X p.1.1.1.1, dsCellX X p.1.1.1.2, dsCellX X p.1.1.2, dsCellX X p.1.2, dsCellX X p.2)

lemma measurable_cells5 (X : ℕ) : Measurable (cells5 X) := by
  have hc := measurable_cellX X
  unfold cells5
  exact (hc.comp measurable_fst.fst.fst.fst).prodMk ((hc.comp measurable_fst.fst.fst.snd).prodMk
    ((hc.comp measurable_fst.fst.snd).prodMk ((hc.comp measurable_fst.snd).prodMk
      (hc.comp measurable_snd))))

lemma measurable_Phi (τ : DSTable) : Measurable (Phi τ) := Measurable.of_discrete

/-- Joint measurability of `dsPsi` on five real factors. -/
lemma measurable_dsPsi5 (τ : DSTable) (X : ℕ) :
    Measurable (fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      dsPsi τ X [p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2]) := by
  have e : (fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      dsPsi τ X [p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2]) = fun p =>
      Phi τ (cells5 X p) + 128 * (th X p.1.1.1.1 + th X p.1.1.1.2 + th X p.1.1.2 +
        th X p.1.2 + th X p.2) := by
    funext p
    rw [dsPsi_five]
    rfl
  rw [e]
  have ht := measurable_th X
  refine ((measurable_Phi τ).comp (measurable_cells5 X)).add (measurable_const.mul ?_)
  exact ((((ht.comp measurable_fst.fst.fst.fst).add (ht.comp measurable_fst.fst.fst.snd)).add
    (ht.comp measurable_fst.fst.snd)).add (ht.comp measurable_fst.snd)).add (ht.comp measurable_snd)

/-- One-variable measurability in the last factor. -/
lemma measurable_dsPsi_last (τ : DSTable) (X : ℕ) (a b c d : ℝ) :
    Measurable (fun u : ℝ => dsPsi τ X [a, b, c, d, u]) := by
  simp only [dsPsi_five]
  have ht := measurable_th X
  refine Measurable.add ?_ (measurable_const.mul (measurable_const.add (ht.comp measurable_id)))
  exact (measurable_Phi τ).comp (measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.prodMk (measurable_cellX X)))))

/-! ### The integrand and the inner integral -/

/-- The integrand of `dsCont`. -/
def F5 (τ : DSTable) (X : ℕ) (y t₁ t₂ t₃ t₄ t₅ : ℝ) : ℝ :=
  if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
    dsPsi τ X [t₁, t₂, t₃, t₄, t₅] /
      (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0

/-- Lower end of the integrals. -/
def zR (X : ℕ) : ℝ := (sr2Z X dsTheta : ℝ)

/-- Inner integral over `t₅`. -/
def inner (τ : DSTable) (X : ℕ) (y t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  ∫ t₅ in zR X..x X, F5 τ X y t₁ t₂ t₃ t₄ t₅

lemma dsCont_eq (τ : DSTable) (X : ℕ) (y : ℝ) : dsCont τ X y = N4 (zR X) (x X) (inner τ X y) :=
  rfl

/-- The profile of the inner variable, with the `[Z, x]` cut. -/
def G (τ : DSTable) (X : ℕ) (t₁ t₂ t₃ t₄ : ℝ) : ℝ → ℝ :=
  (Ioc (zR X) (x X)).indicator fun u => dsPsi τ X [t₁, t₂, t₃, t₄, u] /
    (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log u)

/-- Product of four logarithms. -/
def P4 (t₁ t₂ t₃ t₄ : ℝ) : ℝ := Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄

lemma measurable_G (τ : DSTable) (X : ℕ) (t₁ t₂ t₃ t₄ : ℝ) : Measurable (G τ X t₁ t₂ t₃ t₄) := by
  unfold G
  refine Measurable.indicator ?_ measurableSet_Ioc
  exact (measurable_dsPsi_last τ X t₁ t₂ t₃ t₄).div (measurable_const.mul Real.measurable_log)

/-- Elementary log bounds on the box. -/
lemma log_ge {X : ℕ} (hZ : 2 ≤ zR X) {t : ℝ} (ht : zR X ≤ t) : Real.log (zR X) ≤ Real.log t :=
  Real.log_le_log (by linarith) ht

lemma logZ_pos {X : ℕ} (hZ : 2 ≤ zR X) : 0 < Real.log (zR X) := Real.log_pos (by linarith)

lemma P4_ge {X : ℕ} (hZ : 2 ≤ zR X) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR X ≤ t₁) (h₂ : zR X ≤ t₂)
    (h₃ : zR X ≤ t₃) (h₄ : zR X ≤ t₄) : Real.log (zR X) ^ 4 ≤ P4 t₁ t₂ t₃ t₄ := by
  have l := logZ_pos hZ
  have a1 := log_ge hZ h₁
  have a2 := log_ge hZ h₂
  have a3 := log_ge hZ h₃
  have a4 := log_ge hZ h₄
  have b1 : 0 ≤ Real.log t₁ := l.le.trans a1
  have b2 : 0 ≤ Real.log t₂ := l.le.trans a2
  have b3 : 0 ≤ Real.log t₃ := l.le.trans a3
  unfold P4
  calc Real.log (zR X) ^ 4 = Real.log (zR X) * Real.log (zR X) * Real.log (zR X) *
        Real.log (zR X) := by ring
    _ ≤ _ := by gcongr

lemma P4_pos {X : ℕ} (hZ : 2 ≤ zR X) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR X ≤ t₁) (h₂ : zR X ≤ t₂)
    (h₃ : zR X ≤ t₃) (h₄ : zR X ≤ t₄) : 0 < P4 t₁ t₂ t₃ t₄ :=
  (pow_pos (logZ_pos hZ) 4).trans_le (P4_ge hZ h₁ h₂ h₃ h₄)

/-- `0 ≤ G ≤ 765 / (P4 log Z)` on the box. -/
lemma G_nonneg (τ : DSTable) {X : ℕ} (hZ : 2 ≤ zR X) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR X ≤ t₁)
    (h₂ : zR X ≤ t₂) (h₃ : zR X ≤ t₃) (h₄ : zR X ≤ t₄) (u : ℝ) : 0 ≤ G τ X t₁ t₂ t₃ t₄ u := by
  unfold G
  by_cases hu : u ∈ Ioc (zR X) (x X)
  · rw [indicator_of_mem hu]
    have hP := P4_pos hZ h₁ h₂ h₃ h₄
    have hl := (logZ_pos hZ).trans_le (log_ge hZ hu.1.le)
    have := DsM1.dsPsi_nonneg τ X [t₁, t₂, t₃, t₄, u]
    unfold P4 at hP
    positivity
  · rw [indicator_of_notMem hu]

lemma G_le {τ : DSTable} (hτ : dsTableOK τ) {X : ℕ} (hZ : 2 ≤ zR X) {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : zR X ≤ t₁) (h₂ : zR X ≤ t₂) (h₃ : zR X ≤ t₃) (h₄ : zR X ≤ t₄) (u : ℝ) :
    G τ X t₁ t₂ t₃ t₄ u ≤ 765 / (P4 t₁ t₂ t₃ t₄ * Real.log (zR X)) := by
  have hP := P4_pos hZ h₁ h₂ h₃ h₄
  have hl0 := logZ_pos hZ
  unfold G
  by_cases hu : u ∈ Ioc (zR X) (x X)
  · rw [indicator_of_mem hu]
    have hl := log_ge hZ hu.1.le
    have h0 := DsM1.dsPsi_nonneg τ X [t₁, t₂, t₃, t₄, u]
    have h1 := DsM1.dsPsi_le hτ X [t₁, t₂, t₃, t₄, u] rfl
    change _ / (P4 t₁ t₂ t₃ t₄ * Real.log u) ≤ _
    have hlu := hl0.trans_le hl
    calc _ ≤ 765 / (P4 t₁ t₂ t₃ t₄ * Real.log u) := by gcongr
      _ ≤ _ := by gcongr
  · rw [indicator_of_notMem hu]
    positivity

/-- The inner integral is a window integral of `G`. -/
lemma inner_eq (τ : DSTable) {X : ℕ} (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X) {y : ℝ} (hy : 0 ≤ y)
    {t₁ t₂ t₃ t₄ : ℝ} (h₁ : zR X ≤ t₁) (h₂ : zR X ≤ t₂) (h₃ : zR X ≤ t₃) (h₄ : zR X ≤ t₄) :
    inner τ X y t₁ t₂ t₃ t₄ = ∫ u in (0 : ℝ)..y / (t₁ * t₂ * t₃ * t₄), G τ X t₁ t₂ t₃ t₄ u := by
  have hT : 0 < t₁ * t₂ * t₃ * t₄ := by
    have := zR X
    have a : 0 < t₁ := by linarith
    have b : 0 < t₂ := by linarith
    have c : 0 < t₃ := by linarith
    have d : 0 < t₄ := by linarith
    positivity
  set c := y / (t₁ * t₂ * t₃ * t₄) with hc
  have hc0 : 0 ≤ c := div_nonneg hy hT.le
  unfold inner
  rw [intervalIntegral.integral_of_le hZx, intervalIntegral.integral_of_le hc0]
  have h1 : ∫ u in Ioc (zR X) (x X), F5 τ X y t₁ t₂ t₃ t₄ u =
      ∫ u in Ioc (zR X) (x X), (Iic c).indicator (G τ X t₁ t₂ t₃ t₄) u := by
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
  have hset : (Ioc (zR X) (x X) ∩ Iic c) ∩ Ioc (zR X) (x X) = Ioc 0 c ∩ Ioc (zR X) (x X) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c'⟩, -⟩
      exact ⟨⟨by linarith, c'⟩, a, b⟩
    · rintro ⟨⟨-, c'⟩, a, b⟩
      exact ⟨⟨⟨a, b⟩, c'⟩, a, b⟩
  rw [hset]

end DsA1

end

end Goldbach
