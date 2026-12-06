import Goldbach.DoubleSieve5TypeI2ShellRefinement
import Goldbach.DoubleSieve5TypeI2ShellUnitCharts
import Batteries.Tactic.OpenPrivate

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

open private continuous_maskedBox projected_sum_arc_le from Goldbach.DoubleSieve5TypeI2ShellRefinement

/-- The projected square of a finite weighted collection of masked boxes.
The divisor product lower bound stays explicit for use on the two discarded shells. -/
theorem projected_weighted_masks_le (H : DirichletLZerosOnLine) {K ε : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hK : 1 ≤ K) (hε : 0 < ε) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ (b : TwoSmoothBox) (q : ℕ) [NeZero q],
      b ∈ family X → FixedBox X b K → q ≤ Q X →
      ∀ {ι : Type} (I : Finset ι) (d v : ι → DivisorTriple) (c : ι → ℂ) (D : ℝ),
        0 < D → (∀ i ∈ I, ‖c i‖ ≤ 1 ∧ D ≤ (tripleProduct (d i) : ℝ) ∧
          d i ∈ divisorTriples q ∧ v i ∈ divisorTriples q) →
        (∫ β in wideOffset X q, ∑ a : (ZMod q)ˣ,
          ‖project (chart (fun α => ∑ i ∈ I, c i * maskedBox X b (d i) (v i) α) β) a‖ ^ 2) ≤
          C * (I.card : ℝ) ^ 2 * (Real.sqrt (x X) / D) * x X ^ ε := by
  obtain ⟨C, hC, X₀, h₀, hbound⟩ := ds5_projectedL2 H K ε family hK hε hf
  refine ⟨2 * C, by positivity, X₀, h₀, ?_⟩
  intro X hX b q _ hfamily hb hq ι I d v c D hD h
  let Δ := deltaQ X q
  let M := 2 * C * (Real.sqrt (x X) / D) * x X ^ ε
  let T (i : ι) (α : ℝ) := c i * maskedBox X b (d i) (v i) α
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hs := Real.sqrt_pos.mpr hx
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcont (i : ι) : Continuous (T i) := continuous_const.mul (continuous_maskedBox X b (d i) (v i))
  have hind (i : ι) (hi : i ∈ I) :
      (∫ β in Set.Icc (-Δ) Δ, ∑ a : (ZMod q)ˣ, ‖project (chart (T i) β) a‖ ^ 2) ≤ M := by
    obtain ⟨hc, hdi, hmemd, hmemv⟩ := h i hi
    have hbasic := hbound X hX b q (d i) (v i) hfamily hb hq
      (mem_divisorTriples.mp hmemd) (mem_divisorTriples.mp hmemv)
    let f (β : ℝ) (a : (ZMod q)ˣ) := project (chart (maskedBox X b (d i) (v i)) β) a
    have he (β : ℝ) (a : (ZMod q)ˣ) : project (chart (T i) β) a = c i * f β a :=
      project_smul (c i) (chart (maskedBox X b (d i) (v i)) β) a
    have hm : (∫ β in Set.Icc (-Δ) Δ, ∑ a : (ZMod q)ˣ, ‖project (chart (T i) β) a‖ ^ 2) ≤
        ∫ β in Set.Icc (-Δ) Δ, ∑ a : (ZMod q)ˣ, ‖f β a‖ ^ 2 := by
      simp_rw [he, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [integral_const_mul]
      exact mul_le_of_le_one_left (integral_nonneg fun β => Finset.sum_nonneg fun a _ => sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hc)
    refine (hm.trans hbasic).trans ?_
    calc
      _ = 2 * C * (Real.sqrt (x X) / (tripleProduct (d i) : ℝ)) * x X ^ ε := by
        have hp : 0 < (tripleProduct (d i) : ℝ) := hD.trans_le hdi
        unfold deltaQ
        change C * (q : ℝ) * (x X / (tripleProduct (d i) : ℝ)) *
          (2 / ((q : ℝ) * Real.sqrt (x X))) * x X ^ ε = _
        field_simp
        nlinarith only [Real.sq_sqrt hx.le]
      _ ≤ _ := by
        dsimp [M]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hs.le hD hdi) (by positivity)) (by positivity)
  refine (projected_sum_arc_le (q := q) I T Δ M hM (fun i _ => hcont i) hind).trans_eq ?_
  unfold M
  ring

/-- The smaller denominators cost their count times the uniform per-modulus estimate. -/
theorem lower_moduli_sum_le {X : ℕ} {r E : ℝ} (hx : 0 < x X) {g : ℕ → ℝ}
    (hE : 0 ≤ E)
    (hg : ∀ q ∈ (Icc 1 (Q X)).filter (fun q : ℕ => (q : ℝ) ≤ x X ^ (1 / 2 - r)),
      g q ≤ E * Real.sqrt (x X)) :
    (∑ q ∈ (Icc 1 (Q X)).filter (fun q : ℕ => (q : ℝ) ≤ x X ^ (1 / 2 - r)), g q) ≤
      E * x X ^ (1 - r) := by
  let J := (Icc 1 (Q X)).filter (fun q : ℕ => (q : ℝ) ≤ x X ^ (1 / 2 - r))
  have hJ : J ⊆ Icc 1 ⌊x X ^ (1 / 2 - r)⌋₊ :=
    fun _ hq => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
      Nat.le_floor (Finset.mem_filter.mp hq).2⟩
  have hc : (J.card : ℝ) ≤ x X ^ (1 / 2 - r) := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hJ)).trans ?_
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Nat.floor_le (Real.rpow_nonneg hx.le (1 / 2 - r))
  calc
    _ ≤ ∑ _q ∈ J, E * Real.sqrt (x X) := Finset.sum_le_sum hg
    _ = (J.card : ℝ) * (E * Real.sqrt (x X)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ x X ^ (1 / 2 - r) * (E * Real.sqrt (x X)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := calc
      _ = E * (x X ^ (1 / 2 - r) * Real.sqrt (x X)) := by ring
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; congr 1; ring

/-- On the remaining moduli, a product of at least X^r pays for the count. -/
theorem large_divisor_moduli_sum_le {X : ℕ} {r E : ℝ} (hx : 0 < x X) {g : ℕ → ℝ}
    (hE : 0 ≤ E)
    (hg : ∀ q ∈ Icc 1 (Q X), g q ≤ E * (Real.sqrt (x X) / x X ^ r)) :
    (∑ q ∈ Icc 1 (Q X), g q) ≤ E * x X ^ (1 - r) := by
  have hcount : ((Icc 1 (Q X)).card : ℝ) ≤ Real.sqrt (x X) := by
    simpa only [Q, Nat.card_Icc, Nat.add_sub_cancel] using Nat.floor_le (Real.sqrt_nonneg (x X))
  calc
    _ ≤ ∑ _q ∈ Icc 1 (Q X), E * (Real.sqrt (x X) / x X ^ r) := Finset.sum_le_sum hg
    _ = ((Icc 1 (Q X)).card : ℝ) * (E * (Real.sqrt (x X) / x X ^ r)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (x X) * (E * (Real.sqrt (x X) / x X ^ r)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := calc
      _ = E * (Real.sqrt (x X) * Real.sqrt (x X) / x X ^ r) := by ring
      _ = _ := by
        rw [Real.mul_self_sqrt hx.le]
        have h := Real.rpow_sub hx 1 r
        rw [Real.rpow_one] at h
        rw [h]

end

end Goldbach.DoubleSieve5TypeI2Shell
