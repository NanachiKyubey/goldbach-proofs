import Goldbach.DoubleSieve5TypeI2ShellSmoothingError
import Goldbach.DoubleSieve5TypeI2ShellLarge

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

def taperedBudget (X : ℕ) (A : Finset ℕ) (b : TwoSmoothBox) (ρ r : ℝ) : ℝ :=
  x X * (1 / x X ^ ρ + 1 / m A) + Real.sqrt (x X) * b.short + x X ^ (1 - r) +
    x X ^ (1 + 90 * r) / Real.sqrt (m A) * (1 + b.short ^ 2 / x X ^ (1 / 4 : ℝ))

def TaperedRetainedEstimate : Prop :=
  DirichletLZerosOnLine →
    ∀ (ρ level r K ε : ℝ) (family : ℕ → Set TwoSmoothBox),
    0 < ρ → 0 < level → 0 < r → r < 1 / 400 → 1 ≤ K → 0 < ε →
    HasMaskedTwists family → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : TwoSmoothBox) (arc : ℝ → ArcData) (E : BoxEndpoints),
        A ⊆ Icc X (Y X) → 0 < m A →
        b ∈ family X → FixedBox X b K → RetainedSides X b r →
        E.Matches b → x X / 8 ≤ E.productLo → E.productHi ≤ 2 * x X →
        (∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α)) →
        MeasurableSet (DS5Plan.spectrum X A level (x X ^ ρ) arc) →
        (∫ α in DS5Plan.spectrum X A level (x X ^ ρ) arc,
          ‖taperedBox X b E (x X ^ (-10 * r)) α‖ ^ 2) ≤
          C * x X ^ ε * taperedBudget X A b ρ r

theorem continuous_cutWeightedBox (X : ℕ) (b : TwoSmoothBox) (g : Fin 6 → ℕ → ℝ)
    (mask : ℕ → ℕ → ℕ → Prop) : Continuous (cutWeightedBox X b g mask) := by
  unfold cutWeightedBox
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun v _ =>
    continuous_finsetSum _ fun w _ => ?_
  split_ifs
  · exact continuous_const.mul (continuous_const.mul
      (LinnikAssembly.continuous_e_mul ((n * v * w : ℕ) : ℝ)))
  · exact continuous_const

theorem norm_add_sq_le (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith only [sq_nonneg (‖z‖ - ‖w‖)]

/-- Add the global Parseval error to the bound on the tapered polynomial. -/
theorem ds5_retained_shell_of_tapered (hT : TaperedRetainedEstimate) : RetainedShellEstimate := by
  intro H ρ level r K ε family hρ hl hr hr' hK hε hf
  obtain ⟨C₁, hC₁, X₁, hX₁, h₁⟩ := hT H ρ level r K ε family hρ hl hr hr' hK hε hf
  obtain ⟨C₂, hC₂, X₂, _, h₂⟩ := smoothing_error_parseval hr hr' hK hε hf
  refine ⟨2 * (C₁ + C₂), by positivity, max X₁ X₂, hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX A b arc hA hm hfamily hb hrange harc hS
  obtain ⟨E, hE, hlo, hhi⟩ := fixedBox_endpoints hb
  let S := DS5Plan.spectrum X A level (x X ^ ρ) arc
  let D := taperedBox X b E (x X ^ (-10 * r))
  let F := boxSum X b
  let err (α : ℝ) := F α - D α
  have hF : Continuous F := continuous_boxSum X b
  have hD : Continuous D := continuous_cutWeightedBox X b _ _
  have hJ : S ⊆ Set.Ico (0 : ℝ) 1 := fun _ h => h.1
  have hJ' : S ⊆ Set.Icc (0 : ℝ) 1 := hJ.trans Set.Ico_subset_Icc_self
  have hS₁ : IntegrableOn (fun α => ‖F α‖ ^ (2 : ℕ)) S := (hF.norm.pow _).integrableOn_Icc.mono_set hJ'
  have hS₂ : IntegrableOn (fun α => ‖D α‖ ^ (2 : ℕ)) S := (hD.norm.pow _).integrableOn_Icc.mono_set hJ'
  have hJerr : IntegrableOn (fun α => ‖err α‖ ^ (2 : ℕ)) (Set.Ico (0 : ℝ) 1) :=
    ((hF.sub hD).norm.pow _).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hsErr : (∫ α in S, ‖err α‖ ^ (2 : ℕ)) ≤ C₂ * x X ^ ε * x X ^ (1 - 10 * r) :=
    (setIntegral_mono_set hJerr (ae_of_all _ fun _ => sq_nonneg _) hJ.eventuallyLE).trans
      (h₂ X (by omega) b E hfamily hb hrange hE)
  have hsTap : (∫ α in S, ‖D α‖ ^ (2 : ℕ)) ≤ C₁ * x X ^ ε * taperedBudget X A b ρ r :=
    h₁ X (by omega) A b arc E hA hm hfamily hb hrange hE hlo hhi harc hS
  have hErr : 0 ≤ x X ^ (1 - 10 * r) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hTp : 0 ≤ taperedBudget X A b ρ r := by
    have hshort : 0 ≤ b.short := zero_le_one.trans hb.1
    have hx : 0 ≤ x X := Nat.cast_nonneg _
    unfold taperedBudget
    positivity
  calc
    _ ≤ ∫ α in S, 2 * (‖err α‖ ^ (2 : ℕ) + ‖D α‖ ^ (2 : ℕ)) := by
      refine setIntegral_mono_on hS₁ (((hJerr.mono_set hJ).add hS₂).const_mul _) hS fun α _ => ?_
      simpa only [err, sub_add_cancel] using norm_add_sq_le (err α) (D α)
    _ = 2 * ((∫ α in S, ‖err α‖ ^ (2 : ℕ)) + ∫ α in S, ‖D α‖ ^ (2 : ℕ)) := by
      rw [integral_const_mul, integral_add (hJerr.mono_set hJ) hS₂]
    _ ≤ 2 * (C₂ * x X ^ ε * x X ^ (1 - 10 * r) + C₁ * x X ^ ε * taperedBudget X A b ρ r) :=
      mul_le_mul_of_nonneg_left (add_le_add hsErr hsTap) (by norm_num)
    _ ≤ _ := by
      have h := add_nonneg (mul_nonneg hC₁.le hErr) (mul_nonneg hC₂.le hTp)
      have hpow : 0 ≤ x X ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have he : retainedBudget X A b ρ r = x X ^ (1 - 10 * r) + taperedBudget X A b ρ r := by
        unfold retainedBudget taperedBudget
        ring
      rw [he]
      nlinarith only [mul_nonneg h (show 0 ≤ 2 * x X ^ ε by positivity)]

end

end Goldbach.DoubleSieve5TypeI2Shell
