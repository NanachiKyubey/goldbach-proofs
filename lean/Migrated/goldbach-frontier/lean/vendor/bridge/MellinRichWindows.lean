import MellinSharpEnergy
import MellinReflectedSurvivors

namespace GoldbachBridge.GRHTransfer

open Finset Filter Formalism.MainNotions
open scoped Classical

/-- Uniform quadratic-logarithmic mean after arbitrary deletions on either side. -/
theorem mellin_log_square_surviving_mean (hζ : MellinZetaStrip) :
    ∃ A d : ℝ, 1 ≤ A ∧ 0 < d ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      A*(1+Real.log (4*(X:ℝ)))^2 ≤ (H:ℝ) → H ≤ X → ∀ F₁ F₂ : Finset ℕ,
      (F₁.card:ℝ) ≤ d*X/Real.log (2*(X:ℝ)) → (F₂.card:ℝ) ≤ d*X/Real.log (2*(X:ℝ)) →
      mellinPairMeanConstant*(X:ℝ)*H/(Real.log X)^2 ≤
        ∑ Y ∈ Ioc X (X+H), ((mellinSurvivingPairs X Y F₁ F₂).card:ℝ) := by
  obtain ⟨K,hK,hE⟩ := mellin_quadratic_grid_energy hζ
  have fixed : MellinFixedHeightEnergy K := by
    intro X h hX hh hhX
    have hx : (8:ℝ) ≤ X := by exact_mod_cast hX
    exact hE X h _ hX hh hhX (by linarith) le_rfl
  obtain ⟨A,d,hA,hd,h⟩ := mellin_poor_surviving_centers hζ hK fixed (ε := (1/512:ℝ)) (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨256*A,d/2,by linarith,half_pos hd,?_⟩
  filter_upwards [eventually_ge_atTop (2*T+256)] with X hX
  intro H hwidth hHX F₁ F₂ hF₁ hF₂
  let Z := 4*X/5
  have hx : 256 ≤ X := by omega
  have hz : T ≤ Z := by dsimp [Z]; omega
  have hzx : (Z:ℝ) ≤ X := by exact_mod_cast (show Z ≤ X by dsimp [Z]; omega)
  have hz₁ : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by dsimp [Z]; omega)
  let L := 1+Real.log (4*(X:ℝ))
  let Lz := 1+Real.log (4*(Z:ℝ))
  have hlz : 1 ≤ Lz := by dsimp [Lz]; linarith [Real.log_nonneg (show 1 ≤ 4*(Z:ℝ) by linarith)]
  have hL : Lz ≤ L := add_le_add_right
    (Real.log_le_log (by linarith) (by linarith)) 1
  have hl₁ : 1 ≤ L^2 := one_le_pow₀ (hlz.trans hL)
  change 256*A*L^2 ≤ (H:ℝ) at hwidth
  have hH : 256 ≤ H := by
    exact_mod_cast (show (256:ℝ) ≤ H by nlinarith only [hwidth,one_le_mul_of_one_le_of_one_le hA hl₁])
  have step := mellin_div128_ge_div256 hH
  have hsmall : A*Lz^2 ≤ ((H/128:ℕ):ℝ) := calc
    _ ≤ A*L^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hlz) hL 2)
      (zero_le_one.trans hA)
    _ ≤ _ := by linarith
  have sub : H/128 ≤ Z := by dsimp [Z]; omega
  apply mellin_surviving_mean_of_few_bad_centers hx hH hHX F₁ F₂
  · exact hT Z hz (H/128) hsmall sub F₁ (mellin_rescaled_deletion_budget hx hd.le F₁ hF₁)
  · exact hT Z hz (H/128) hsmall sub F₂ (mellin_rescaled_deletion_budget hx hd.le F₂ hF₂)

/-- A fixed positive fraction of all targets in each quadratic-logarithmic window
are even and retain many central prime pairs after two independently chosen deletions. -/
def MellinResilientWindowDensity : Prop :=
  ∃ A d κ b : ℝ, 1 ≤ A ∧ 0 < d ∧ 0 < κ ∧ 0 < b ∧
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, A*(1+Real.log (4*(X:ℝ)))^2 ≤ (H:ℝ) → H ≤ X →
    ∀ F₁ F₂ : Finset ℕ, (F₁.card:ℝ) ≤ d*X/Real.log (2*(X:ℝ)) →
      (F₂.card:ℝ) ≤ d*X/Real.log (2*(X:ℝ)) →
      κ*H ≤ ((mellinSurvivingTargets X H F₁ F₂ (b*X/(Real.log X)^2)).card:ℝ)

theorem mellin_resilient_log_square_windows (hζ : MellinZetaStrip) : MellinResilientWindowDensity := by
  obtain ⟨A,d,hA,hd,hmean⟩ := mellin_log_square_surviving_mean hζ
  obtain ⟨κ,b,hκ,hb,hdensity⟩ := mellin_surviving_density_of_mean mellin_pair_mean_constant_pos
  refine ⟨A,d,κ,b,hA,hd,hκ,hb,?_⟩
  filter_upwards [hmean,hdensity] with X hm hden
  intro H hH hHX F₁ F₂ hF₁ hF₂
  have hw := (le_mul_of_one_le_left (sq_nonneg (1+Real.log (4*(X:ℝ)))) hA).trans hH
  exact hden H F₁ F₂ hw hHX (hm H hH hHX F₁ F₂ hF₁ hF₂)

/-- The unmodified central prime-pair mean at every large starting point. -/
theorem mellin_log_square_prime_pair_mean (hζ : MellinZetaStrip) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      A*(1+Real.log (4*(X:ℝ)))^2 ≤ (H:ℝ) → H ≤ X →
      mellinPairMeanConstant*(X:ℝ)*H/(Real.log X)^2 ≤
        ∑ Y ∈ Ioc X (X+H), ((mellinCentralGoldbachPairs X Y).card:ℝ) := by
  obtain ⟨A,d,hA,hd,h⟩ := mellin_log_square_surviving_mean hζ
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with X hm hx
  intro H hH hHX
  have hxr : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hl : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by linarith)
  have hF : ((∅:Finset ℕ).card:ℝ) ≤ d*X/Real.log (2*(X:ℝ)) := by
    simp only [card_empty,Nat.cast_zero]
    positivity
  simpa [mellinSurvivingPairs] using hm H hH hHX ∅ ∅ hF hF

end GoldbachBridge.GRHTransfer
