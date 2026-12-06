import Goldbach.DoubleSieve5PiecesResidual
import Goldbach.PowerSavingRowsAuxMean
import Goldbach.SieveRangeShellAuxFourier

/-! Use the exact grid contract of Theorem 1B before choosing the prefix exponent. -/

namespace Goldbach.DS5Pieces
open Finset DS5Plan
open scoped Classical
noncomputable section

theorem primeSide_r (p : Params) : srR p.primeSide = p.r := by
  unfold Params.primeSide srR
  ring

theorem primeSide_lambda (p : Params) : srLambda p.primeSide = p.r / 10 := by
  rw [srLambda, primeSide_r]

theorem primeSide_eps (p : Params) : srEps p.primeSide = p.r / 1000 := by
  rw [srEps, primeSide_lambda]
  ring

theorem primeSide_height (p : Params) (X : ℕ) :
    srBmin X p.primeSide = x X ^ (1 / 60 : ℝ) := by
  norm_num [srBmin, srNu, Params.primeSide]

theorem targets_grid_input {X : ℕ} {p : Params} {A : Finset ℕ} (hA : DS5Plan.Targets X p A) :
    A ⊆ Icc X (Y X) ∧ x X ^ p.a ≤ m A := by
  refine ⟨?_, ?_⟩
  · intro n hn
    exact mem_Icc.mpr ((Exc.mem_sumFailures.mp (mem_filter.mp (hA.1 hn)).1).1)
  · rw [m, hA.2]
    exact Nat.le_ceil _

/-- The rational cap from the paper is used whenever the grid saving is large enough.
The frozen existential grid contract also allows a smaller saving. -/
def prefixExponent (a δ : ℝ) : ℝ :=
  min ((a - theta) / 16) (min (1 / 10 ^ 10) (δ / 64))

theorem prefixExponent_properties {a δ : ℝ} (ha : theta < a) (hδ : 0 < δ) :
    0 < prefixExponent a δ ∧ 16 * prefixExponent a δ ≤ a - theta ∧
      prefixExponent a δ ≤ 1 / 10 ^ 10 ∧ prefixExponent a δ ≤ δ / 64 := by
  have hh := min_le_left ((a - theta) / 16) (min (1 / 10 ^ 10) (δ / 64))
  refine ⟨lt_min (by linarith) (lt_min (by norm_num) (by positivity)), by
    unfold prefixExponent; linarith only [hh], ?_, ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem prefixExponent_of_quantitative {a δ : ℝ} (hδ : 64 / 10 ^ 10 ≤ δ) :
    prefixExponent a δ = min ((a - theta) / 16) (1 / 10 ^ 10) := by
  rw [prefixExponent, min_eq_left (show (1 : ℝ) / 10 ^ 10 ≤ δ / 64 by
    norm_num at hδ ⊢; linarith)]

/-- A single record works across the three weights, with room for the grid square budget. -/
theorem choose_prefix_record {a δ : ℝ} (ha : theta < a) (ha' : a < 1 / 6) (hδ : 0 < δ) :
    ∃ p : Params, p.a = a ∧ p.r = prefixExponent a δ ∧ p.r ≤ δ / 64 := by
  obtain ⟨h₀, hgap, hcap, hsave⟩ := prefixExponent_properties ha hδ
  exact ⟨⟨a, ha, ha', prefixExponent a δ, h₀,
    hcap.trans (by norm_num), by linarith⟩, rfl, rfl, hsave⟩

/-- The mesh is chosen after the grid saving and the prefix exponent. -/
theorem choose_freezing_exponent (p : Params) {δ β : ℝ} (hδ : 0 < δ)
    (hr : p.r ≤ δ / 64) (hβ : β < 1) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < srEps p.primeSide / 10 ∧ ξ < (1 - β) / 8 ∧
      4 * p.r + 2 * ξ < δ := by
  let d := min (srEps p.primeSide / 10) (min (δ / 64) ((1 - β) / 8))
  have heps : 0 < srEps p.primeSide := by rw [primeSide_eps]; exact div_pos p.r_pos (by norm_num)
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hl : d ≤ srEps p.primeSide / 10 := min_le_left _ _
  have hδ' : d ≤ δ / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hb : d ≤ (1 - β) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨d / 2, by positivity, by linarith, by linarith, by linarith⟩

/-- The largest admitted prime cells leave fixed room for both prefix dilations. -/
theorem admitted_prime_endpoint {g : Layout} (hg : g = leftLayout ∨ g = rightLayout)
    {b : ℕ} (hb : g.admit b) :
    (b + 1 : ℕ) / (g.H : ℝ) ≤ 1 / 8 + theta / 4 - 1 / 600 := by
  rcases hg with rfl | rfl
  · have h := hb.2
    norm_num [leftLayout] at h
    have hb' : b + 1 ≤ 35 := by omega
    have hb'' : ((b + 1 : ℕ) : ℝ) ≤ 35 := Nat.cast_le.mpr hb'
    norm_num [leftLayout, theta] at *
    linarith
  · have h := hb.2
    norm_num [rightLayout] at h
    have hb' : b + 1 ≤ 24 := by omega
    have hb'' : ((b + 1 : ℕ) : ℝ) ≤ 24 := Nat.cast_le.mpr hb'
    norm_num [rightLayout, theta] at *
    linarith

theorem cell_dilation_slack {a δ : ℝ} (ha : theta < a) (hδ : 0 < δ) {g : Layout}
    (hg : g = leftLayout ∨ g = rightLayout) {b : ℕ} (hb : g.admit b) :
    ((b + 1 : ℕ) : ℝ) / g.H + 2 * prefixExponent a δ <
      1 / 8 + a / 4 - 1 / 1200 := by
  have h := admitted_prime_endpoint hg hb
  have hcap := (prefixExponent_properties ha hδ).2.2.1
  norm_num at hcap
  linarith

/-- Specialize only the parameters and target set of the frozen grid conclusion. -/
theorem choose_record_of_typeI2_grid (hgrid : DS5Plan.typeI2Grid)
    (H : DirichletLZerosOnLine) {a K : ℝ} (ha : theta < a) (ha' : a < 1 / 6) (hK : 1 ≤ K)
    (family : ℕ → Set TwoSmoothBox) (hf : HasMaskedTwists family) :
    ∃ (δ C : ℝ) (p : Params), 0 < δ ∧ 0 < C ∧ p.a = a ∧ p.r = prefixExponent a δ ∧
      p.r ≤ δ / 64 ∧ sr2Eventually fun X =>
        ∀ (A : Finset ℕ) (b : TwoSmoothBox), DS5Plan.Targets X p A → b ∈ family X →
          FixedBox X b K → b.short ≤ x X ^ (1 / 8 + a / 4 - 1 / 1200) →
          gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (boxSum X b) ≤
            C * x X ^ (1 - δ) := by
  have hθ : (29 / 225 : ℝ) < a := ha
  obtain ⟨δ, C, hδ, hC, X₀, hX₀, hbox⟩ :=
    hgrid H a (1 / 1200) (1 / 60) K family (by linarith) (by norm_num) (by norm_num)
      (lt_min (by linarith) (by norm_num)) hK hf
  obtain ⟨p, hp, hr, hsave⟩ := choose_prefix_record ha ha' hδ
  refine ⟨δ, C, p, hδ, hC, hp, hr, hsave, X₀, hX₀, fun X hX A b hA hb hfix hshort => ?_⟩
  obtain ⟨hAY, hm⟩ := targets_grid_input hA
  rw [hp] at hm
  rw [primeSide_height]
  exact hbox X hX A b hAY hm hb hfix hshort

/-- Summing the grid boxes costs the square of the total outer weight, including
multiplicity from prefix choices and the freezing mesh. -/
theorem thin_of_box_sum {ι : Type*} (p : Params) (T : TypeSum)
    (I : ℕ → Finset ι) (w : ℕ → ι → ℝ) (b : ℕ → ι → TwoSmoothBox)
    {δ τ C B : ℝ} (hδ : 2 * τ < δ) (hC : 0 < C) (hB : 0 < B)
    (h : sr2Eventually fun X =>
      (∀ α : ℝ, T X p α = ∑ i ∈ I X, (w X i : ℂ) * boxSum X (b X i) α) ∧
      (∀ i ∈ I X, 0 ≤ w X i) ∧ (∑ i ∈ I X, w X i) ≤ B * x X ^ τ ∧
      ∀ (A : Finset ℕ) (i : ι), DS5Plan.Targets X p A → i ∈ I X →
        gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (boxSum X (b X i)) ≤
          C * x X ^ (1 - δ)) :
    Thin T p := by
  obtain ⟨X₀, hX₀, hbound⟩ := h
  refine ⟨δ - 2 * τ, B ^ 2 * C, sub_pos.mpr hδ, by positivity, X₀, hX₀, ?_⟩
  intro X hX A hA
  obtain ⟨hEq, hw, hsum, hboxes⟩ := hbound X hX
  have hx0 := zero_lt_one.trans (SieveRangePieces.one_lt_x (hX₀.trans hX))
  rw [show T X p = _ from funext hEq]
  calc
    _ ≤ (∑ i ∈ I X, w X i) ^ 2 * (C * x X ^ (1 - δ)) :=
      Rows.gridMean_weighted_sum_le _ _ _ _ _ _ hw (fun i hi => hboxes A i hA hi)
    _ ≤ (B * x X ^ τ) ^ 2 * (C * x X ^ (1 - δ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hw) hsum 2) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le, mul_mul_mul_comm, ← Real.rpow_add hx0]
      congr 2
      push_cast
      ring

/-- Finitely many independent small-square errors can be assigned to the same discarded part. -/
theorem thin_add (p : Params) {T E : TypeSum} (hT : Thin T p) (hE : Thin E p) :
    Thin (fun X P α => T X P α + E X P α) p := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, X₁, hX₁, h₁⟩ := hT
  obtain ⟨δ₂, C₂, hδ₂, hC₂, X₂, hX₂, h₂⟩ := hE
  let δ := min δ₁ δ₂
  refine ⟨δ, 2 * C₁ + 2 * C₂, lt_min hδ₁ hδ₂, by positivity, max X₁ X₂, by omega, ?_⟩
  intro X hX A hA
  have hx := SieveRangePieces.one_lt_x (show 3 ≤ X by omega)
  have hδ₁' : δ ≤ δ₁ := min_le_left _ _
  have hδ₂' : δ ≤ δ₂ := min_le_right _ _
  have hp₁ := Real.rpow_le_rpow_of_exponent_le hx.le (show 1 - δ₁ ≤ 1 - δ by linarith)
  have hp₂ := Real.rpow_le_rpow_of_exponent_le hx.le (show 1 - δ₂ ≤ 1 - δ by linarith)
  have he₁ := (h₁ X (show X₁ ≤ X by omega) A hA).trans (mul_le_mul_of_nonneg_left hp₁ hC₁.le)
  have he₂ := (h₂ X (show X₂ ≤ X by omega) A hA).trans (mul_le_mul_of_nonneg_left hp₂ hC₂.le)
  refine (Rows.gridMean_add_le _ _ _ _).trans ?_
  linarith only [he₁, he₂]

end
end Goldbach.DS5Pieces
