import Goldbach.DoubleSieve2
import Goldbach.FewPairsDS2Gap
import Goldbach.FewPairsDS2Closing

/-! The DS2 bound on even integers with few ordered representations as a sum of two primes. -/

namespace Goldbach

open Finset FewPairsDS2
open scoped Classical

noncomputable section

private theorem quarter_bound_of_test {τm τp : DSTable} {c : ℝ}
    (H : DirichletLZerosOnLine) (hTest : Test τm τp c)
    (hPrime : BranchDead ds2PrimeWhole (ds2W τm false) (c / 2))
    (hRough : BranchDead (ds2RWhole τm) (ds2W τp true) (c / 2)) (p : DS2Params) :
    sr2Eventually fun X => ((quarter fewPairs X).card : ℝ) ≤ x X ^ p.a := by
  obtain ⟨Xt, hXt, ht⟩ := hTest H p
  obtain ⟨Xp, _, hp⟩ := hPrime p
  obtain ⟨Xr, _, hr⟩ := hRough p
  refine ⟨max Xt (max Xp Xr), hXt.trans (le_max_left _ _), fun X hX => ?_⟩
  obtain ⟨htX, hrest⟩ := max_le_iff.mp hX
  obtain ⟨hpX, hrX⟩ := max_le_iff.mp hrest
  by_contra! hlarge
  let A := quarter fewPairs X
  have hA : FewPairsDS2.Targets X p A := ⟨quarter_subset, hlarge.le⟩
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
`n / (192000 * log(n)^2)` ordered prime pairs, for every `θ > 11/84`. -/
theorem goldbach_few_pairs_eleven_84ths (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : (11 / 84 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter fun n =>
        Even n ∧ (primePairs n : ℝ) < (1 / 192000 : ℝ) * (n : ℝ) / Real.log n ^ 2).card : ℝ) ≤
        C * (X : ℝ) ^ θ := by
  have hgap := gap_of ds2_signs_minus_of ds2_signs_plus_of ds2_R_basic_of ds2_classes_of
    (ds2_marked_mean_of ds2_rough_count_of ds_delay_of) ds2_rho_regular_of ds2_rho_mass2_of
    ds2_rho_mass5_of ds_delay_of ds2_grid_error_of ds2_mean_lower_of dsTau2Minus dsTau2Plus ds2_certificate
  have htest := test_of hgap
  obtain ⟨hOKm, hOKp, hsm, hsp, -⟩ := ds2_certificate
  have hSignsM := ds2_signs_minus_of dsTau2Minus hOKm hsm
  have hSignsP := ds2_signs_plus_of dsTau2Plus hOKp hsp
  obtain ⟨hPn, -, hPe, hPw⟩ := ds2_prime_whole_of H
  have hRwin := ds2_R_window_of ds2_step_window_closed
  have hc : (0 : ℝ) < 1 / 96000 / 2 := by norm_num
  have hdead1 := branch_of ds2PrimeWhole dsPrimeStep (fun p => srEps p.primeSide) false
    (ds2W dsTau2Minus false) (ds2TypeI dsTau2Minus false) (ds2Rect dsTau2Minus false) _ hc
    (fun p => ⟨le_rfl, by linarith only [DoubleSieve2Whole.primeSide_eps_pos p]⟩)
    hPn (prime_low H) hPe hPw (ds2_rect_sizes_of false) ((ds2_weight_norm_of dsTau2Minus).1 hSignsM)
    (ds2_decomposition_of dsTau2Minus false) (ds2_rect_modes_of dsTau2Minus hOKm false)
    (ds2_typeI_mass_of dsTau2Minus hOKm false)
  have hdead2 := branch_of (ds2RWhole dsTau2Minus) (ds2RStep dsTau2Minus) (fun p => 2 * srEps p.primeSide) true
    (ds2W dsTau2Plus true) (ds2TypeI dsTau2Plus true) (ds2Rect dsTau2Plus true) _ hc
    (fun p => ⟨by linarith only [DoubleSieve2Whole.primeSide_eps_pos p], le_rfl⟩)
    (ds2_R_norm_of ds2_R_basic_of ds2_rho_regular_of dsTau2Minus hOKm)
    (rough_low_of_window hRwin ds2_rho_regular_of H hOKm)
    (ds2_R_envelope_of ds2_rho_regular_of dsTau2Minus hOKm) (hRwin H dsTau2Minus hOKm)
    (ds2_rect_sizes_of true) ((ds2_weight_norm_of dsTau2Plus).2 hSignsP)
    (ds2_decomposition_of dsTau2Plus true) (ds2_rect_modes_of dsTau2Plus hOKp true)
    (ds2_typeI_mass_of dsTau2Plus hOKp true)
  have hthird : ds2Theta < 1 / 3 := by norm_num [ds2Theta]
  let p : DS2Params := ⟨min θ (1 / 3), lt_min hθ hthird, min_le_right _ _⟩
  have ha : 0 ≤ p.a := (by norm_num [ds2Theta] : 0 ≤ ds2Theta).trans p.gap.le
  obtain ⟨C, hC, hbound⟩ := dyadic_bound_of_quarters ha (quarter_bound_of_test H htest hdead1 hdead2 p)
  refine ⟨C, hC, fun X hX => ?_⟩
  have hfilter : ((Icc X (2 * X)).filter fun n =>
      Even n ∧ (primePairs n : ℝ) < (1 / 192000 : ℝ) * (n : ℝ) / Real.log n ^ 2) =
      (Icc X (2 * X)).filter fewPairs := by
    ext n
    simp only [mem_filter, fewPairs]
  rw [hfilter]
  refine (hbound X hX).trans ?_
  have hx : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (min_le_left θ (1 / 3))) hC.le

end

end Goldbach
