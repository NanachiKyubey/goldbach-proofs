import Goldbach.DoubleSieve6PiecesGrid
import Goldbach.DoubleSieve5PiecesGeometry
import Goldbach.DoubleSieve5PiecesMesh
import Goldbach.DoubleSieve5PiecesSquareful
import Batteries.Tactic.OpenPrivate

/-! Energy and dyad estimates at the selected lower-range record. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open DS5Plan (TwoSmoothBox boxSum)
open SieveRangePieces (one_lt_x one_le_L mem_sides_bounds)
open scoped Classical

noncomputable section

open private average_squared from Goldbach.SieveRangePieces

/-- The Type I level need only be strictly below `(1+a)/2`. -/
theorem ordinary_typeI_thin (p : RangeParams) (T : TypeSum) {u : ℝ}
    (hu : 2 * u < 1 + p.a)
    (hlevel : ∀ ε : ℝ, 0 < ε → sr2Eventually fun X =>
      ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
        ‖T X (α_k X k)‖ ≤ x X ^ ε * (x X ^ u + x X / B_k X k)) :
    Thin T p := by
  let ρ : ℝ := 1 / 60
  let s := min (1 + p.a - 2 * u) (min ρ p.a)
  have ha : 0 < p.a := by linarith [p.eighth_lt, p.gap]
  have hs : 0 < s := lt_min (by linarith) (lt_min (by norm_num [ρ]) ha)
  have hsu : s ≤ 1 + p.a - 2 * u := min_le_left _ _
  have hsρ : s ≤ ρ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hsa : s ≤ p.a := le_trans (min_le_right _ _) (min_le_right _ _)
  let ε := s / 10
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Xt, _, ht⟩ := hlevel ε hε
  obtain ⟨Xe, _, he⟩ := sr_level_energy_of ε hε
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of 1 ε 10 hε
  refine ⟨s / 2, 6, by positivity, by norm_num, max Xt (max Xe Xl), by omega, ?_⟩
  intro X hX A hA
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  let B := srBmin X p.primeSide
  let S := srUpper X A B
  obtain ⟨hAY, hm⟩ := targets_grid_input hA
  have hm0 : 0 < m A := (Real.rpow_pos_of_pos hx0 _).trans_le hm
  have hAne : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hm0)
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    rw [p.height_eq]
    exact Real.one_le_rpow hx.le (by norm_num)
  have hS : S ⊆ srSpec X A := filter_subset _ _
  have hgrid : S ⊆ grid (P X) := hS.trans (filter_subset _ _)
  have hL : 1 ≤ L X := one_le_L hX3
  have hη : 1 / srEta X ^ 2 = L X ^ 10 := by
    rw [srEta, div_pow, one_pow, ← pow_mul, one_div_div]
    norm_num
  have hLε : L X ^ 10 ≤ x X ^ ε := by simpa using hl X (show Xl ≤ X by omega)
  have hma : 1 / m A ≤ x X ^ (-p.a) := by
    rw [Real.rpow_neg hx0.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hm
  have hBr : 1 / B = x X ^ (-ρ) := by
    dsimp only [B, ρ]
    rw [p.height_eq, Real.rpow_neg hx0.le, one_div]
  have hcard : ((S.card : ℝ) / P X) ≤ x X ^ ε * x X ^ (-p.a) := calc
    _ ≤ ((srSpec X A).card : ℝ) / P X :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hS)) (Nat.cast_nonneg _)
    _ ≤ 1 / (srEta X ^ 2 * m A) := sr_spectrum_size_of X A hX3 hAne hAY
    _ = L X ^ 10 * (1 / m A) := by rw [← hη, ← one_div_mul_one_div]
    _ ≤ _ := mul_le_mul hLε hma (by positivity) (by positivity)
  have henergy : srAvg X S (fun k => (x X / B_k X k) ^ 2) ≤
      (x X ^ (1 + ε) * x X ^ ε) * (x X ^ (-ρ) + x X ^ (-p.a)) := calc
    _ ≤ x X ^ (1 + ε) / srEta X ^ 2 * (1 / B + 1 / m A) :=
      he X (by omega) A hAne hAY B hB1
    _ = (x X ^ (1 + ε) * L X ^ 10) * (x X ^ (-ρ) + 1 / m A) := by
      rw [div_eq_mul_one_div, hη, hBr]
    _ ≤ _ := by gcongr
  have hcap (v : ℝ) (hv : v ≤ 1 - s / 2) : x X ^ v ≤ x X ^ (1 - s / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx.le hv
  calc
    _ ≤ 2 * (x X ^ ε) ^ 2 * ((x X ^ u) ^ 2 * ((S.card : ℝ) / P X) +
          srAvg X S (fun k => (x X / B_k X k) ^ 2)) := by
        apply average_squared
        intro k hk
        exact ht X (by omega) k (hgrid hk) (mem_filter.mp hk).2
    _ ≤ 2 * (x X ^ ε) ^ 2 * ((x X ^ u) ^ 2 * (x X ^ ε * x X ^ (-p.a)) +
          (x X ^ (1 + ε) * x X ^ ε) * (x X ^ (-ρ) + x X ^ (-p.a))) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hcard (sq_nonneg _)) henergy) (by positivity)
    _ = 2 * (x X ^ (2 * u - p.a + 3 * ε) +
          x X ^ (1 - ρ + 4 * ε) + x X ^ (1 - p.a + 4 * ε)) := by
        simp only [← Real.rpow_mul_natCast hx0.le, mul_add, ← Real.rpow_add hx0]
        push_cast
        ring_nf
        simp only [← Real.rpow_add hx0]
        ring_nf
    _ ≤ 6 * x X ^ (1 - s / 2) := by
      have h₁ := hcap (2 * u - p.a + 3 * ε) (by dsimp only [ε]; linarith only [hs, hsu])
      have h₂ := hcap (1 - ρ + 4 * ε) (by
        refine (add_le_add (sub_le_sub_left hsρ 1) (le_refl (4 * ε))).trans ?_
        change 1 - s + 4 * (s / 10) ≤ 1 - s / 2
        linarith only [hs])
      have h₃ := hcap (1 - p.a + 4 * ε) (by dsimp only [ε]; linarith only [hs, hsa])
      linarith only [h₁, h₂, h₃]

/-- Summing the grid boxes costs the square of the total outer weight, including
multiplicity from prefix choices and the freezing mesh. -/
theorem thin_of_box_sum {ι : Type*} (p : RangeParams) (T : TypeSum)
    (I : ℕ → Finset ι) (w : ℕ → ι → ℝ) (b : ℕ → ι → TwoSmoothBox)
    {δ τ C B : ℝ} (hδ : 2 * τ < δ) (hC : 0 < C) (hB : 0 < B)
    (h : sr2Eventually fun X =>
      (∀ α : ℝ, T X α = ∑ i ∈ I X, (w X i : ℂ) * boxSum X (b X i) α) ∧
      (∀ i ∈ I X, 0 ≤ w X i) ∧ (∑ i ∈ I X, w X i) ≤ B * x X ^ τ ∧
      ∀ (A : Finset ℕ) (i : ι), Targets X p.a A → i ∈ I X →
        gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (boxSum X (b X i)) ≤
          C * x X ^ (1 - δ)) :
    Thin T p := by
  obtain ⟨X₀, hX₀, hbound⟩ := h
  refine ⟨δ - 2 * τ, B ^ 2 * C, sub_pos.mpr hδ, by positivity, X₀, hX₀, ?_⟩
  intro X hX A hA
  obtain ⟨hEq, hw, hsum, hboxes⟩ := hbound X hX
  have hx0 := zero_lt_one.trans (SieveRangePieces.one_lt_x (hX₀.trans hX))
  rw [show T X = _ from funext hEq]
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
theorem thin_add (p : RangeParams) {T E : TypeSum} (hT : Thin T p) (hE : Thin E p) :
    Thin (fun X α => T X α + E X α) p := by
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

/-- The physical cutoff is at `2X`, so a stopped prime gives the fixed factor `2^cutoff`. -/
private theorem crossing_size {X s : ℕ} (hX : 3 ≤ X) (p : RangeParams)
    (hs : firstCrossing (sr2Z (Y X) p.t) (x X ^ p.r) s) :
    (s : ℝ) < (2 : ℝ) ^ p.t * x X ^ (p.t + p.r) := by
  have hx := one_lt_x hX
  have hx0 := zero_lt_one.trans hx
  have hD := Real.one_lt_rpow hx p.r_pos
  have hp := Nat.minFac_prime (firstCrossing_ne_one hD hs)
  have hmin : (s.minFac : ℝ) < x (Y X) ^ p.t :=
    Nat.lt_ceil.mp (hs.1.2.2 _ (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd s, hs.1.1.ne'⟩))
  have hY : x (Y X) = 2 * x X := by simp [x, Y]
  have heq : (s : ℝ) = ((s / s.minFac : ℕ) : ℝ) * s.minFac := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.minFac_dvd s)).symm
  calc
    _ < x X ^ p.r * (x (Y X) ^ p.t) := by
      rw [heq]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hs.2.2.le hmin (Nat.cast_nonneg _)
        (Real.rpow_pos_of_pos hx0 _)
    _ = _ := by
      rw [hY, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le]
      rw [mul_left_comm, ← Real.rpow_add hx0, add_comm p.r]

/-- All stopped dyads that can meet either physical support or the core support. -/
def stoppedBoxes (p : RangeParams) : Boxes := fun X =>
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ k ∈ J_N b.1, ∃ s ∈ J_N b.2,
      firstCrossing (sr2Z (Y X) p.t) (x X ^ p.r) s ∧
        x X / 8 < ((k * s : ℕ) : ℝ) ∧ k * s ≤ Y X

theorem stoppedBoxes_dim (p : RangeParams) : BoxDim (stoppedBoxes p) p := by
  let t := p.t
  let closing := srLambda p.primeSide
  have hclosing : closing = p.r / 10 := p.lambda_eq
  have hgap : 0 < p.a - closing - (t + p.r) := by
    dsimp only [t]
    linarith [p.stop_slack, p.r_pos]
  have hgap' : 0 < 1 - (p.a - closing) := by linarith [p.a_lt, p.r_pos]
  obtain ⟨X₁, hX₁, hpow⟩ := ps_log_budget_of (4 * (2 : ℝ) ^ t)
    (p.a - closing - (t + p.r)) 0 hgap
  obtain ⟨X₂, _, hlong⟩ := ps_log_budget_of 2 (1 - (p.a - closing)) 0 hgap'
  refine ⟨max X₁ X₂, hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  have h4 : 4 * (2 : ℝ) ^ t ≤ x X ^ (p.a - closing - (t + p.r)) := by
    simpa [abs_of_nonneg (show 0 ≤ 4 * (2 : ℝ) ^ t by positivity)] using hpow X (by omega)
  have cap : (2 : ℝ) ^ t * x X ^ (t + p.r) ≤ x X ^ (p.a - closing) / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ = (4 * (2 : ℝ) ^ t) * x X ^ (t + p.r) := by ring
      _ ≤ x X ^ (p.a - closing - (t + p.r)) * x X ^ (t + p.r) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0, sub_add_cancel]
  have cap' : x X ^ (p.a - closing) / 4 ≤ x X / 8 := by
    have h2 : 2 ≤ x X ^ (1 - (p.a - closing)) := by simpa using hlong X (show X₂ ≤ X by omega)
    have h := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le (p.a - closing))
    rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one] at h
    linarith
  constructor
  · calc
      (stoppedBoxes p X).card ≤ (srSides X ×ˢ srSides X).card := card_filter_le _ _
      _ ≤ dyadicLevels (Y X) ^ 2 := by
        rw [card_product, pow_two]
        apply Nat.mul_le_mul <;> exact card_image_le.trans_eq (card_range _)
  · intro b hb
    obtain ⟨hside, k, hk, s, hs, hstop, hmin, hmax⟩ := mem_filter.mp hb
    obtain ⟨hM, hN⟩ := mem_product.mp hside
    have hM0 := (mem_sides_bounds hM).1
    have hN0 := (mem_sides_bounds hN).1
    obtain ⟨hMk, hk2⟩ := mem_Ico.mp hk
    obtain ⟨hNs, hs2⟩ := mem_Ico.mp hs
    have hstop_hi := (crossing_size hX3 p hstop).trans_le cap
    have hM2 : 2 ≤ b.1 := by
      by_contra! h
      have hk1 : k = 1 := by omega
      rw [hk1, one_mul] at hmin
      exact hmin.not_ge (hstop_hi.le.trans cap')
    have hNs' : (b.2 : ℝ) ≤ s := Nat.cast_le.mpr hNs
    have hs2' : (s : ℝ) < 2 * b.2 := by exact_mod_cast hs2
    exact ⟨hM2, hN0, (Nat.mul_le_mul hMk hNs).trans hmax,
      by linarith only [hstop.2.1, hs2'], hNs'.trans hstop_hi.le⟩

/-- The bound is independent of the number of intervals used by the freezing mesh. -/
private theorem freezing_error_thin (W : DSWeight) (p : RangeParams) (G : Finset ℝ) {ξ K β : ℝ}
    (hξ : 0 < ξ) (hK : 1 ≤ K) (hβ : β < 1) (hG : ∀ g ∈ G, 0 < g ∧ g ≤ β)
    (hsupp : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      W X n ≠ 0 → ∃ g ∈ G, n ∈ wall X g ξ K)
    (hcoef : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ n ∈ Icc 1 (Y X), |W X n| ≤ C * x X ^ ε) :
    Thin (dsWhat W) p := by
  let s := min ξ (1 - β)
  have hs : 0 < s := lt_min hξ (sub_pos.mpr hβ)
  have hsξ : s ≤ ξ := min_le_left _ _
  have hsβ : β ≤ 1 - s := by linarith [min_le_right ξ (1 - β)]
  obtain ⟨C, hC, Xc, _, hc⟩ := hcoef (s / 4) (by positivity)
  obtain ⟨Xs, hXs, hS⟩ := hsupp
  let D : ℝ := G.card * (4 + 128 * K)
  have hD : 0 ≤ D := by
    dsimp [D]
    have hK0 : 0 ≤ K := by linarith
    positivity
  refine ⟨s / 2, D * C ^ 2 + 1, by positivity, by positivity,
    max Xc Xs, by omega, ?_⟩
  intro X hX A _
  have hX3 : 3 ≤ X := by omega
  have hx : 1 < x X := SieveRangePieces.one_lt_x hX3
  have hx0 : 0 < x X := zero_lt_one.trans hx
  let S := G.biUnion (fun g => wall X g ξ K)
  have hSY : S ⊆ Icc 1 (Y X) := by
    intro n hn
    obtain ⟨g, _, hg⟩ := mem_biUnion.mp hn
    exact (mem_filter.mp hg).1
  have hwall (g : ℝ) (hg : g ∈ G) :
      ((wall X g ξ K).card : ℝ) ≤ (4 + 128 * K) * x X ^ (1 - s) := by
    obtain ⟨hg0, hgβ⟩ := hG g hg
    have h4 : (4 : ℝ) ^ g ≤ 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
        (hgβ.trans hβ.le)
    have h16 : (16 : ℝ) ^ g ≤ 16 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
        (hgβ.trans hβ.le)
    have hpow := Real.rpow_le_rpow_of_exponent_le hx.le (hgβ.trans hsβ)
    have hwidth := Real.rpow_le_rpow_of_exponent_le hx.le (show 1 - ξ ≤ 1 - s by linarith)
    have hK0 : 0 ≤ K := by linarith
    calc
      _ ≤ (4 : ℝ) ^ g * x X ^ g + (4 : ℝ) ^ g * (2 * K * (16 : ℝ) ^ g) * x X ^ (1 - ξ) :=
        wall_card_le hX3 hg0 hK
      _ ≤ 4 * x X ^ (1 - s) + 4 * (2 * K * 16) * x X ^ (1 - s) := by
        exact add_le_add (mul_le_mul h4 hpow (by positivity) (by norm_num))
          (mul_le_mul (mul_le_mul h4 (mul_le_mul_of_nonneg_left h16 (by positivity))
            (by positivity) (by norm_num)) hwidth (by positivity) (by positivity))
      _ = _ := by ring
  have hcard : (S.card : ℝ) ≤ D * x X ^ (1 - s) := calc
    _ ≤ ∑ g ∈ G, ((wall X g ξ K).card : ℝ) := by
      exact_mod_cast (card_biUnion_le : S.card ≤ ∑ g ∈ G, (wall X g ξ K).card)
    _ ≤ ∑ _g ∈ G, (4 + 128 * K) * x X ^ (1 - s) := sum_le_sum hwall
    _ = _ := by rw [sum_const, nsmul_eq_mul]; simp only [D, mul_assoc]
  have hzero (n : ℕ) (hn : n ∈ Icc 1 (Y X)) (ho : n ∉ S) : W X n = 0 := by
    by_contra hne
    obtain ⟨g, hg, hng⟩ := hS X (by omega) n hn hne
    exact ho (mem_biUnion.mpr ⟨g, hg, hng⟩)
  have hsub : srUpper X A (srBmin X p.primeSide) ⊆ grid (P X) :=
    (filter_subset _ _).trans (filter_subset _ _)
  calc
    _ ≤ gridMean (P X) (grid (P X)) (dsWhat W X) := Rows.gridMean_mono _ hsub _
    _ ≤ (S.card : ℝ) * (C * x X ^ (s / 4)) ^ 2 :=
      gridMean_of_coefficient_support X W S hSY hzero (fun n hn => hc X (by omega) n (hSY hn))
    _ ≤ D * x X ^ (1 - s) * (C * x X ^ (s / 4)) ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = D * C ^ 2 * x X ^ (1 - s / 2) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
      rw [mul_mul_mul_comm, ← Real.rpow_add hx0]
      congr 2
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)

/-- A single discarded polynomial whose coefficients have already been summed
over all prefix and factorization choices. -/
theorem freezing_error_of_divisor_bound (W : DSWeight) (p : RangeParams) (G : Finset ℝ)
    {ξ K β C : ℝ} (hξ : 0 < ξ) (hK : 1 ≤ K) (hβ : β < 1)
    (hG : ∀ g ∈ G, 0 < g ∧ g ≤ β) (hC : 0 < C) (l : ℕ)
    (hsupp : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      W X n ≠ 0 → ∃ g ∈ G, n ∈ wall X g ξ K)
    (hcoef : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      |W X n| ≤ C * L X * (n.divisors.card : ℝ) ^ l) :
    Thin (dsWhat W) p := by
  apply freezing_error_thin W p G hξ hK hβ hG hsupp
  intro ε hε
  obtain ⟨Xb, hXb, hb⟩ := hcoef
  obtain ⟨Xd, _, hd⟩ := divisor_log_subpower hC hε l
  refine ⟨1, by norm_num, max Xb Xd, hXb.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  rw [one_mul]
  exact (hb X (by omega) n hn).trans (hd X (by omega) n hn)

/-- The pointwise Type I estimate uses the height alone, which is the same
for every DS5 and DS6 prime-side proxy. -/
theorem thin_of_typeI_intervals {ι : Type*} (p : RangeParams) {u : ℝ}
    (hu : u ≤ 1) (hlevel : 2 * u < 1 + p.a)
    (pieces : ℕ → ℕ → Finset ι) (data : ℕ → ℕ → ι → TypeIInterval)
    (hbudget : ∀ ε : ℝ, 0 < ε → sr2Eventually fun X =>
      ∀ k ∈ Icc 1 (Y X), (∑ i ∈ pieces X k, ‖(data X k i).weight‖) ≤ x X ^ ε ∧
        (x X ^ u < (k : ℝ) → pieces X k = ∅)) :
    Thin (typeIPolynomial pieces data) p := by
  let proxy : DS5Plan.Params :=
    ⟨3 / 20, by norm_num [DS5Plan.theta], by norm_num, 1 / 1000,
      by norm_num, by norm_num, by norm_num [DS5Plan.theta]⟩
  apply ordinary_typeI_thin p _ hlevel
  obtain h := DS5Pieces.ordinary_typeI_level proxy hu pieces data hbudget
  simpa only [DS5Pieces.primeSide_height, p.height_eq] using h

/-- A saving on the full grid suffices at the upper rich spectrum. -/
theorem thin_of_full_grid (p : RangeParams) (T : TypeSum) {δ C : ℝ} (hδ : 0 < δ)
    (hC : 0 < C) (h : sr2Eventually fun X =>
      gridMean (P X) (grid (P X)) (T X) ≤ C * x X ^ (1 - δ)) : Thin T p := by
  obtain ⟨X₀, hX₀, h⟩ := h
  exact ⟨δ, C, hδ, hC, X₀, hX₀, fun X hX A _ =>
    (Rows.gridMean_mono _ ((filter_subset _ _).trans (filter_subset _ _)) _).trans (h X hX)⟩

/-- Squarefree deletion after all factorization terms on a rough output
have been summed. -/
theorem thin_of_squareful (p : RangeParams) (W : DSWeight) {C : ℝ} (hC : 0 < C) (l : ℕ)
    (hbound : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      |W X n| ≤ C * L X * (n.divisors.card : ℝ) ^ l) :
    Thin (fun X => dsWhat (fun X n => if DS5Plan.squareful X p.t n then W X n else 0) X) p := by
  let T : DSWeight := fun X n => if DS5Plan.squareful X p.t n then W X n else 0
  have ht : 0 < p.t := by linarith [p.eighth_lt]
  obtain ⟨X₁, hX₁, h⟩ := hbound
  obtain ⟨X₂, _, hp⟩ := divisor_log_subpower hC (show 0 < p.t / 4 by positivity) l
  apply thin_of_full_grid p _ (show 0 < p.t / 2 by positivity) (C := 4) (by norm_num)
  refine ⟨max X₁ X₂, by omega, ?_⟩
  intro X hX
  have hX3 : 3 ≤ X := by omega
  have hx := zero_lt_one.trans (one_lt_x hX3)
  let S := (Icc 1 (Y X)).filter (DS5Plan.squareful X p.t)
  have hS : S ⊆ Icc 1 (Y X) := filter_subset _ _
  change gridMean (P X) (grid (P X)) (dsWhat T X) ≤ _
  calc
    _ ≤ (S.card : ℝ) * (x X ^ (p.t / 4)) ^ 2 := by
      apply gridMean_of_coefficient_support X T S hS
      · intro n hn ho
        exact if_neg (fun hs => ho (mem_filter.mpr ⟨hn, hs⟩))
      · intro n hn
        simpa only [T, if_pos (mem_filter.mp hn).2] using
          (h X (by omega) n (hS hn)).trans (hp X (by omega) n (hS hn))
    _ ≤ (4 * x X ^ (1 - p.t)) * (x X ^ (p.t / 4)) ^ 2 :=
      mul_le_mul_of_nonneg_right (squareful_card_le hX3 p.t) (sq_nonneg _)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, mul_assoc, ← Real.rpow_add hx]
      congr 2
      push_cast
      ring

end

end Goldbach.DS6.Pieces
