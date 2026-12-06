import Goldbach.DoubleSieve3
import Goldbach.FewPairsDS3Gap
import Goldbach.FewPairsDS3Closing

/-! The DS3 bound on even integers with few ordered representations as a sum of two primes. -/

namespace Goldbach

open Finset FewPairsDS3
open scoped Classical

noncomputable section

private theorem quarter_bound_of_test {τm τp : DSTable} {c : ℝ}
    (H : DirichletLZerosOnLine) (hTest : Test τm τp c)
    (hPrime : BranchDead ds3PrimeWhole (ds3W τm false) (c / 2))
    (hRough : BranchDead (ds3RWhole τm) (ds3W τp true) (c / 2)) (p : DS3Params) :
    sr2Eventually fun X => ((quarter fewPairs X).card : ℝ) ≤ x X ^ p.a := by
  obtain ⟨Xt, hXt, ht⟩ := hTest H p
  obtain ⟨Xp, _, hp⟩ := hPrime p
  obtain ⟨Xr, _, hr⟩ := hRough p
  refine ⟨max Xt (max Xp Xr), hXt.trans (le_max_left _ _), fun X hX => ?_⟩
  obtain ⟨htX, hrest⟩ := max_le_iff.mp hX
  obtain ⟨hpX, hrX⟩ := max_le_iff.mp hrest
  by_contra! hlarge
  let A := quarter fewPairs X
  have hA : FewPairsDS3.Targets X p A := ⟨quarter_subset, hlarge.le⟩
  have hmass := ht X htX A (subset_refl _)
  have h₁ := hp X hpX A hA
  have h₂ := hr X hrX A hA
  linarith only [hmass, h₁, h₂]

/-- Four consecutive lower quarters and the left endpoint cover the dyadic interval. -/
private theorem dyadic_bound_of_quarters {Q : ℕ → Prop} {a : ℝ} (ha : 0 ≤ a)
    (hT : sr2Eventually fun X => ((quarter Q X).card : ℝ) ≤ x X ^ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter Q).card : ℝ) ≤ C * (X : ℝ) ^ a := by
  obtain ⟨X₀, _, hAt⟩ := hT
  refine GeneralTargets.dyadic_bound_of_eventually (B := fun X => (Icc X (2 * X)).filter Q)
    (X₁ := max X₀ 4) (C := 1 + 4 * (2 : ℝ) ^ a) (fun _ => filter_subset _ _) ha (by positivity) ?_
  intro X hX hlarge
  obtain ⟨hX₀, hX4⟩ := max_le_iff.mp hlarge
  let X₁ := X + X / 4
  let X₂ := X₁ + X₁ / 4
  let X₃ := X₂ + X₂ / 4
  have hcover : 2 * X ≤ X₃ + X₃ / 4 := by
    dsimp only [X₁, X₂, X₃]
    by_cases h10 : 10 ≤ X
    · omega
    · have h9 : X ≤ 9 := by omega
      interval_cases X <;> omega
  have hsub : (Icc X (2 * X)).filter Q ⊆
      insert X (quarter Q X ∪ quarter Q X₁ ∪ quarter Q X₂ ∪ quarter Q X₃) := by
    intro n hn
    obtain ⟨hnrange, hQ⟩ := mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hnrange
    have hin (Z : ℕ) (hlo : Z < n) (hhi : n ≤ Z + Z / 4) : n ∈ quarter Q Z :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, hQ⟩
    rw [mem_insert]
    by_cases heq : n = X
    · exact Or.inl heq
    right
    simp only [mem_union]
    by_cases h1 : n ≤ X₁
    · exact Or.inl (Or.inl (Or.inl (hin X (by omega) h1)))
    by_cases h2 : n ≤ X₂
    · exact Or.inl (Or.inl (Or.inr (hin X₁ (by omega) h2)))
    by_cases h3 : n ≤ X₃
    · exact Or.inl (Or.inr (hin X₂ (by omega) h3))
    exact Or.inr (hin X₃ (by omega) (hnhi.trans hcover))
  have hcard : ((Icc X (2 * X)).filter Q).card ≤
      1 + ((quarter Q X).card + (quarter Q X₁).card + (quarter Q X₂).card + (quarter Q X₃).card) := by
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
    have h1 := card_union_le (quarter Q X) (quarter Q X₁)
    have h2 := card_union_le (quarter Q X ∪ quarter Q X₁) (quarter Q X₂)
    have h3 := card_union_le (quarter Q X ∪ quarter Q X₁ ∪ quarter Q X₂) (quarter Q X₃)
    omega
  have hcardR : (((Icc X (2 * X)).filter Q).card : ℝ) ≤
      1 + (((quarter Q X).card : ℝ) + (quarter Q X₁).card + (quarter Q X₂).card + (quarter Q X₃).card) := by
    exact_mod_cast hcard
  have hpiece (Z : ℕ) (hlo : X ≤ Z) (hhi : Z ≤ 2 * X) :
      ((quarter Q Z).card : ℝ) ≤ (2 : ℝ) ^ a * (X : ℝ) ^ a := calc
    _ ≤ x Z ^ a := hAt Z (hX₀.trans hlo)
    _ ≤ (2 * (X : ℝ)) ^ a := Real.rpow_le_rpow (by unfold x; positivity)
      (by unfold x; exact_mod_cast hhi) ha
    _ = _ := Real.mul_rpow (by norm_num) (by positivity)
  have h0 := hpiece X le_rfl (by omega)
  have h1 := hpiece X₁ (by dsimp only [X₁]; omega) (by dsimp only [X₁]; omega)
  have h2 := hpiece X₂ (by dsimp only [X₁, X₂]; omega) (by dsimp only [X₁, X₂]; omega)
  have h3 := hpiece X₃ (by dsimp only [X₁, X₂, X₃]; omega) (by dsimp only [X₁, X₂, X₃]; omega)
  have hpow : 1 ≤ (X : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) ha
  nlinarith only [hcardR, h0, h1, h2, h3, hpow]

/-- Under Dirichlet GRH, all but `O(X^θ)` of the even integers in `[X, 2X]` have at least
`n / (96000 * log(n)^2)` ordered prime pairs, for every `θ > 17/131`. -/
theorem goldbach_few_pairs_seventeen_131sts (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : (17 / 131 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter fun n =>
        Even n ∧ (primePairs n : ℝ) < (1 / 96000 : ℝ) * (n : ℝ) / Real.log n ^ 2).card : ℝ) ≤
        C * (X : ℝ) ^ θ := by
  have hgap := gap_of ds3_signs_minus_of ds3_signs_plus_of ds3_R_basic_of ds3_classes_of
    (ds3_marked_mean_of ds3_rough_count_of ds_delay_of) ds3_rho_regular_of ds3_rho_mass2_of
    ds3_rho_mass5_of ds_delay_of ds3_grid_error_of ds3_mean_lower_of dsTau3Minus dsTau3Plus ds3_certificate_1500
  have htest := test_of hgap
  obtain ⟨hOKm, hOKp, hsm, hsp, -⟩ := ds3_certificate_1500
  have hSignsM := ds3_signs_minus_of dsTau3Minus hOKm hsm
  have hSignsP := ds3_signs_plus_of dsTau3Plus hOKp hsp
  obtain ⟨hPn, -, hPe, hPw⟩ := ds3_prime_whole_of H
  have hRwin := ds3_R_window_of ds3_step_window_closed
  have hc : (0 : ℝ) < 1 / 48000 / 2 := by norm_num
  have hdead1 := branch_of ds3PrimeWhole dsPrimeStep (fun p => srEps p.primeSide) false
    (ds3W dsTau3Minus false) (ds3TypeI dsTau3Minus false) (ds3Rect dsTau3Minus false) _ hc
    (fun p => ⟨le_rfl, by linarith only [DoubleSieve3Whole.primeSide_eps_pos p]⟩)
    hPn (prime_low H) hPe hPw (ds3_rect_sizes_of false) ((ds3_weight_norm_of dsTau3Minus).1 hSignsM)
    (ds3_decomposition_of dsTau3Minus false) (ds3_rect_modes_of dsTau3Minus hOKm false)
    (ds3_typeI_mass_of dsTau3Minus hOKm false)
  have hdead2 := branch_of (ds3RWhole dsTau3Minus) (ds3RStep dsTau3Minus) (fun p => 2 * srEps p.primeSide) true
    (ds3W dsTau3Plus true) (ds3TypeI dsTau3Plus true) (ds3Rect dsTau3Plus true) _ hc
    (fun p => ⟨by linarith only [DoubleSieve3Whole.primeSide_eps_pos p], le_rfl⟩)
    (ds3_R_norm_of ds3_R_basic_of ds3_rho_regular_of dsTau3Minus hOKm)
    (rough_low_of_window hRwin ds3_rho_regular_of H hOKm)
    (ds3_R_envelope_of ds3_rho_regular_of dsTau3Minus hOKm) (hRwin H dsTau3Minus hOKm)
    (ds3_rect_sizes_of true) ((ds3_weight_norm_of dsTau3Plus).2 hSignsP)
    (ds3_decomposition_of dsTau3Plus true) (ds3_rect_modes_of dsTau3Plus hOKp true)
    (ds3_typeI_mass_of dsTau3Plus hOKp true)
  have hthird : ds3Theta < 1 / 3 := by norm_num [ds3Theta]
  let p : DS3Params := ⟨min θ (1 / 3), lt_min hθ hthird, min_le_right _ _⟩
  have ha : 0 ≤ p.a := (by norm_num [ds3Theta] : 0 ≤ ds3Theta).trans p.gap.le
  obtain ⟨C, hC, hbound⟩ := dyadic_bound_of_quarters ha (quarter_bound_of_test H htest hdead1 hdead2 p)
  refine ⟨C, hC, fun X hX => ?_⟩
  have hfilter : ((Icc X (2 * X)).filter fun n =>
      Even n ∧ (primePairs n : ℝ) < (1 / 96000 : ℝ) * (n : ℝ) / Real.log n ^ 2) =
      (Icc X (2 * X)).filter fewPairs := by
    ext n
    simp only [mem_filter, fewPairs]
  rw [hfilter]
  refine (hbound X hX).trans ?_
  have hx : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (min_le_left θ (1 / 3))) hC.le

end

end Goldbach
