import Goldbach.DoubleSieve6AnalyticEnergyBranch
import Goldbach.DoubleSieve6AnalyticEnergyGrid
import Goldbach.DoubleSieve6AnalyticEnergyDiscards
import Goldbach.DoubleSieve6Pieces
import Batteries.Tactic.OpenPrivate

/-! Keep the exact DS6 column decompositions and pay for each discarded sum
on the effective-size spectrum. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open DS5Plan (TwoSmoothBox HasMaskedTwists FixedBox boxSum)
open SieveRangePieces (one_lt_x)
open scoped Classical

noncomputable section

open private average_squared from Goldbach.SieveRangePieces
open private ordinaryTuples ordinaryData ordinary_data_budget ordinary_coefficient_eq
  from Goldbach.DoubleSieve6PiecesTypeI
open private frozen_total_weight from Goldbach.DoubleSieve6PiecesFrozenFamily
open private columnTuples columnData column_modes stopped_rectangle_add from Goldbach.DoubleSieve6PiecesAssembly

private def EnergyGridSaving (p : RangeParams) (k : ℕ) (σ δ C : ℝ) : Prop :=
  sr2Eventually fun X =>
    ∀ (A : Finset ℕ) (b : TwoSmoothBox), EnergyTarget X p.a k A → b ∈ primeBoxes X →
      FixedBox X b 64 → b.short ≤ x X ^ (1 / 8 + p.a / 4 - σ) →
      gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (boxSum X b) ≤
        C * x X ^ (1 - δ)

private theorem choose_energy_record (H : DirichletLZerosOnLine) (k : ℕ) (hk : 1 ≤ k)
    {t a : ℝ} (ht : 1 / 8 < t) (ha : t < a) (ha' : a < 1 / 6) :
    ∃ (p : RangeParams) (δ C : ℝ), p.t = t ∧ p.a = a ∧ 0 < δ ∧ 0 < C ∧
      64 * p.r ≤ a - t ∧ p.r ≤ 1 / 10 ^ 10 ∧ p.r ≤ δ / 64 ∧
      EnergyGridSaving p k ((a - t) / 8) δ C := by
  have htwist : HasMaskedTwists primeBoxes :=
    ds5_prime_residual_twists H 1 primeBoxes one_pos (fun _ _ _ hb => by simpa [primeBoxes] using hb)
  obtain ⟨δ, C, hδ, hC, X₀, hX₀, hbox⟩ :=
    energy_typeI2_grid H k hk (ht.trans ha) ha' (σ := (a - t) / 8)
      (by linarith) (by norm_num : (1 : ℝ) ≤ 64) htwist
  let r := min ((a - t) / 64) (min (1 / 10 ^ 10) (δ / 64))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have hgap : r ≤ (a - t) / 64 := min_le_left _ _
  have hcap : r ≤ 1 / 10 ^ 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hsave : r ≤ δ / 64 := (min_le_right _ _).trans (min_le_right _ _)
  let p : RangeParams :=
    ⟨t, a, ht, ha, ha', r, hr, hcap.trans (by norm_num), by linarith⟩
  refine ⟨p, δ, C, rfl, rfl, hδ, hC, by change 64 * r ≤ a - t; linarith,
    hcap, hsave, X₀, hX₀, ?_⟩
  intro X hX A b hA hb hfix hshort
  rw [p.height_eq]
  exact hbox X hX A b hA hb hfix hshort

private theorem ordinary_typeI_energy_thin (p : RangeParams) (k : ℕ) (hk : 1 ≤ k) (T : TypeSum) {u : ℝ}
    (hu : 2 * u < 1 + p.a)
    (hlevel : ∀ ε : ℝ, 0 < ε → sr2Eventually fun X =>
      ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
        ‖T X (α_k X k)‖ ≤ x X ^ ε * (x X ^ u + x X / B_k X k)) :
    EnergyThin T p k := by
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
  obtain ⟨Xe, _, he⟩ := energy_spectrum_budgets k hk p.a ρ ε (by norm_num [ρ]) hε
  refine ⟨s / 2, 6, by positivity, by norm_num, max Xt Xe, by omega, ?_⟩
  intro X hX A hA
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  let S := srUpper X A (srBmin X p.primeSide)
  have hgrid : S ⊆ grid (P X) := (filter_subset _ _).trans (filter_subset _ _)
  obtain ⟨hCard, hEnergy⟩ := he X (by omega) A hA
  have hcard : ((S.card : ℝ) / P X) ≤ x X ^ ε * x X ^ (-p.a) := by
    rw [← Real.rpow_add hx0, ← sub_eq_add_neg]
    simpa only [S, p.height_eq, ρ] using hCard
  have henergy : srAvg X S (fun j => (x X / B_k X j) ^ 2) ≤
      x X ^ (1 + ε) * (x X ^ (-ρ) + x X ^ (-p.a)) := by
    simpa only [S, p.height_eq, Real.rpow_neg hx0.le, one_div, ρ] using hEnergy
  have hcap (v : ℝ) (hv : v ≤ 1 - s / 2) : x X ^ v ≤ x X ^ (1 - s / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx.le hv
  calc
    _ ≤ 2 * (x X ^ ε) ^ 2 * ((x X ^ u) ^ 2 * ((S.card : ℝ) / P X) +
          srAvg X S (fun k => (x X / B_k X k) ^ 2)) := by
        apply average_squared
        intro k hk
        exact ht X (by omega) k (hgrid hk) (mem_filter.mp hk).2
    _ ≤ 2 * (x X ^ ε) ^ 2 * ((x X ^ u) ^ 2 * (x X ^ ε * x X ^ (-p.a)) +
          x X ^ (1 + ε) * (x X ^ (-ρ) + x X ^ (-p.a))) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hcard (sq_nonneg _)) henergy) (by positivity)
    _ = 2 * (x X ^ (2 * u - p.a + 3 * ε) +
          x X ^ (1 - ρ + 3 * ε) + x X ^ (1 - p.a + 3 * ε)) := by
        simp only [← Real.rpow_mul_natCast hx0.le, mul_add, ← Real.rpow_add hx0]
        push_cast
        ring_nf
        simp only [← Real.rpow_add hx0]
        ring_nf
    _ ≤ 6 * x X ^ (1 - s / 2) := by
      have h₁ := hcap (2 * u - p.a + 3 * ε) (by dsimp only [ε]; linarith only [hs, hsu])
      have h₂ := hcap (1 - ρ + 3 * ε) (by
        refine (add_le_add (sub_le_sub_left hsρ 1) (le_refl (3 * ε))).trans ?_
        change 1 - s + 3 * (s / 10) ≤ 1 - s / 2
        linarith only [hs])
      have h₃ := hcap (1 - p.a + 3 * ε) (by dsimp only [ε]; linarith only [hs, hsa])
      linarith only [h₁, h₂, h₃]

private theorem energy_thin_of_typeI_intervals {ι : Type*} (p : RangeParams) (k : ℕ) (hk : 1 ≤ k) {u : ℝ}
    (hu : u ≤ 1) (hlevel : 2 * u < 1 + p.a)
    (pieces : ℕ → ℕ → Finset ι) (data : ℕ → ℕ → ι → TypeIInterval)
    (hbudget : ∀ ε : ℝ, 0 < ε → sr2Eventually fun X =>
      ∀ k ∈ Icc 1 (Y X), (∑ i ∈ pieces X k, ‖(data X k i).weight‖) ≤ x X ^ ε ∧
        (x X ^ u < (k : ℝ) → pieces X k = ∅)) :
    EnergyThin (typeIPolynomial pieces data) p k := by
  let proxy : DS5Plan.Params :=
    ⟨3 / 20, by norm_num [DS5Plan.theta], by norm_num, 1 / 1000,
      by norm_num, by norm_num, by norm_num [DS5Plan.theta]⟩
  apply ordinary_typeI_energy_thin p k hk _ hlevel
  obtain h := DS5Pieces.ordinary_typeI_level proxy hu pieces data hbudget
  simpa only [DS5Pieces.primeSide_height, p.height_eq] using h

private theorem energy_thin_singleUnstopped (g : Grid) (D : Table) (hD : D.Valid) (p : RangeParams) (k : ℕ) (hk : 1 ≤ k)
    (I : ℕ → ℝ × ℝ) {t : ℚ} (hV : g.Valid t) (ht : (t : ℝ) = p.t)
    (hr : 64 * p.r ≤ p.a - p.t) : EnergyThin (dsWhat (singleUnstopped g D p I)) p k := by
  have hlevel : 2 * singleLevel p < 1 + p.a := by unfold singleLevel; linarith [p.r_pos]
  have hlevel' : singleLevel p ≤ 1 := by linarith [p.a_lt]
  obtain ⟨δ, C, hδ, hC, X₁, hX₁, hthin⟩ :=
    energy_thin_of_typeI_intervals p k hk hlevel' hlevel (ordinaryTuples D p) (ordinaryData g D p I)
      (ordinary_data_budget g D hD p I)
  obtain ⟨X₂, _, hcoeff⟩ := ordinary_coefficient_eq g D p I hV ht
  refine ⟨δ, C, hδ, hC, max X₁ X₂, by omega, fun X hX A hA => ?_⟩
  have he : dsWhat (singleUnstopped g D p I) X =
      typeIPolynomial (ordinaryTuples D p) (ordinaryData g D p I) X :=
    funext (polynomial_eq_of_intervals _ _ _ X (hcoeff X (by omega)))
  rw [he]
  exact hthin X (by omega) A hA

private theorem energy_thin_of_box_sum {ι : Type*} (p : RangeParams) (k : ℕ) (T : TypeSum)
    (I : ℕ → Finset ι) (w : ℕ → ι → ℝ) (b : ℕ → ι → TwoSmoothBox)
    {δ τ C B : ℝ} (hδ : 2 * τ < δ) (hC : 0 < C) (hB : 0 < B)
    (h : sr2Eventually fun X =>
      (∀ α : ℝ, T X α = ∑ i ∈ I X, (w X i : ℂ) * boxSum X (b X i) α) ∧
      (∀ i ∈ I X, 0 ≤ w X i) ∧ (∑ i ∈ I X, w X i) ≤ B * x X ^ τ ∧
      ∀ (A : Finset ℕ) (i : ι), EnergyTarget X p.a k A → i ∈ I X →
        gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (boxSum X (b X i)) ≤
          C * x X ^ (1 - δ)) :
    EnergyThin T p k := by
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
private theorem energy_thin_add (p : RangeParams) (k : ℕ) {T E : TypeSum} (hT : EnergyThin T p k) (hE : EnergyThin E p k) :
    EnergyThin (fun X α => T X α + E X α) p k := by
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

private theorem frozenFourier_energy_thin {I : ℕ → ℝ × ℝ} (hI : SharpSupport I) {ξ δ C : ℝ}
    (M : OutputMesh I ξ) (g : Grid) {t : ℚ} (hV : g.Valid t)
    (D : Table) (hD : D.Valid) (p : RangeParams) (k : ℕ) (ht : (t : ℝ) = p.t)
    (hr : 64 * p.r ≤ p.a - p.t) (hC : 0 < C) (hδ : 4 * p.r + 2 * ξ < δ)
    (hGrid : EnergyGridSaving p k ((p.a - p.t) / 8) δ C) : EnergyThin (frozenFourier M g D p) p k := by
  let γ := (δ - (4 * p.r + 2 * ξ)) / 4
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  let C₁ := 192 * coefficientBudget D * ((rectangleKeys g).card : ℝ)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity [coefficientBudget_pos D]
  obtain ⟨X₀, _, hLog⟩ := ps_log_budget_of C₁ γ 4 hγ
  obtain ⟨X₁, _, hBoxes⟩ := hGrid
  obtain ⟨X₂, _, hShort⟩ := frozenRectangleBox_short g hV p ht hr
  apply energy_thin_of_box_sum p k (frozenFourier M g D p) (frozenIndices M g p)
    (fun X i => |frozenScalar D X i|) (frozenBox M g D p)
    (δ := δ) (τ := 2 * p.r + ξ + γ) (B := 1) (by dsimp only [γ]; linarith) hC one_pos
  refine ⟨max 16 (max X₀ (max X₁ X₂)), by omega, ?_⟩
  intro X hX
  have hX3 : 3 ≤ X := by omega
  have hx := zero_lt_one.trans (SieveRangePieces.one_lt_x hX3)
  refine ⟨fun _ => rfl, fun _ _ => abs_nonneg _, ?_, ?_⟩
  · have hlog : C₁ * L X ^ 4 ≤ x X ^ γ := by
      simpa only [abs_of_nonneg hC₁] using hLog X (show X₀ ≤ X by omega)
    calc
      _ ≤ C₁ * L X ^ 4 * x X ^ (2 * p.r + ξ) := frozen_total_weight M g D hD p hX3
      _ ≤ x X ^ γ * x X ^ (2 * p.r + ξ) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := by rw [← Real.rpow_add hx, add_comm γ, one_mul]
  · intro A i hA hi
    obtain ⟨hindex, hwitness⟩ := mem_filter.mp hi
    obtain ⟨hpairs, hlabels⟩ := mem_product.mp (mem_product.mp hindex).1
    obtain ⟨he₁, he₂⟩ := mem_product.mp hpairs
    obtain ⟨hj, _⟩ := mem_product.mp hlabels
    obtain ⟨hS, hUV⟩ := mem_product.mp (mem_product.mp hindex).2
    obtain ⟨hU, hV'⟩ := mem_product.mp hUV
    have h₁ := (mem_Icc.mp (mem_filter.mp he₁).1).1
    have h₂ := (mem_Icc.mp (mem_filter.mp he₂).1).1
    have hj' := mem_range.mp hj
    let out := M.interval X i.1.2.1
    have hlo : x X / 8 ≤ out.1 := (hI X hX3).1.trans (by
      simpa only [out, OutputMesh.interval, dif_pos hj'] using (M.bounds X hX3 ⟨_, hj'⟩).1)
    have hhi : out.2 ≤ 2 * x X := (show out.2 ≤ (I X).2 by
      simpa only [out, OutputMesh.interval, dif_pos hj'] using (M.bounds X hX3 ⟨_, hj'⟩).2.1).trans
      (hI X hX3).2.2
    have hbase : 1 < out.1 := by
      have h16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast (show 16 ≤ X by omega)
      linarith only [hlo, h16]
    obtain ⟨q, hq, u, hu, v, hv, hterm⟩ := hwitness
    have hS' := (SieveRangePieces.mem_sides_bounds hS).1
    have hU' := (SieveRangePieces.mem_sides_bounds hU).1
    have hV'' := (SieveRangePieces.mem_sides_bounds hV').1
    let c := frozenSign (frozenScalar D X i)
    have hfam := frozenRectangleBox_family X hX3 g p i.1.2.2 h₁ h₂ i.2 hS' out c
      (frozenSign_norm _).le
    have hfix := frozenRectangleBox_geometry X g p i.1.2.2 h₁ h₂ i.2 hS' hU' hV'' out hlo hhi c
      hq hu hv hterm
    have hshort := hShort X (show X₂ ≤ X by omega) i.1.2.2 i.1.1.1 i.1.1.2 i.2 out q u v c h₁ h₂
      (mem_filter.mp he₁).2.2.le (mem_filter.mp he₂).2.2.le hbase hhi hq hterm
    exact hBoxes X (by omega) A (frozenBox M g D p X i) hA hfam hfix hshort

private theorem energy_admissible_of_frozen (g : Grid) {t : ℚ} (hV : g.Valid t) (D : Table) (hD : D.Valid)
    (p : RangeParams) (k : ℕ) (hk : 1 ≤ k) (ht : (t : ℝ) = p.t) (hr : 64 * p.r ≤ p.a - p.t)
    (I : ℕ → ℝ × ℝ) (hI : SharpSupport I) (ref : ℕ → ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (href : FreezingReference I ref ξ)
    (hbare : EnergyThin (dsWhat (pairedUnstoppedAt g D p I ref)) p k) :
    EnergyAdmissible (sharpWeight g D p.t I) p k := by
  let T := dsWhat (singleUnstopped g D p I)
  let R := stoppedRectangles p (columnTuples g D) (columnData g D p I)
  let W : DSWeight := undeleted g D p.t I
  let Dsq : DSWeight := fun X n => if DS5Plan.squareful X p.t n then -W X n else 0
  let E : TypeSum := fun X α =>
    (dsWhat (pairedUnstoppedAt g D p I ref) X α + dsWhat (freezingError g D p I ref) X α) + dsWhat Dsq X α
  have hdelete : EnergyThin (dsWhat Dsq) p k := by
    have hC : 0 < 3 * coefficientBudget D := by positivity [coefficientBudget_pos D]
    apply energy_thin_of_squareful p k (fun X n => -W X n) hC 2
    refine ⟨3, le_rfl, fun X hX n hn => ?_⟩
    rw [abs_neg]
    refine (undeleted_abs_le g D hD p.t I hX (mem_Icc.mp hn).1).trans ?_
    gcongr
    exact SieveRangePieces.log_x_le_L hX
  refine ⟨sharpWeight_norm g D hD p.eighth_lt I, T, E, R, stoppedBoxes p, ?_,
    energy_thin_singleUnstopped g D hD p k hk I hV ht hr,
    energy_thin_add p k (energy_thin_add p k hbare (freezingError_energy_thin g hV.denominator_pos D hD p k I ref hξ href))
      hdelete, stoppedBoxes_dim p, column_modes g D hD p I⟩
  refine ⟨3, le_rfl, fun X hX α => ?_⟩
  have ht0 : 0 ≤ p.t := by linarith [p.eighth_lt]
  have hsplit (n : ℕ) : sharpWeight g D p.t I X n =
      singleUnstopped g D p I X n +
        (singleStopped g D p I X n + pairedStopped g D p I X n) +
        ((pairedUnstoppedAt g D p I ref X n + freezingError g D p I ref X n) + Dsq X n) := by
    rw [sharp_eq_undeleted_sub_squareful g D ht0, undeleted, single_prefix_expansion g D p I hX,
      paired_prefix_expansion g D p I hX]
    dsimp only [Dsq, W, freezingError]
    split_ifs
    · rw [undeleted, single_prefix_expansion g D p I hX, paired_prefix_expansion g D p I hX]
      ring
    · ring
  have hswap : dsWhat (sharpWeight g D p.t I) X α =
      dsWhat (fun X n => singleUnstopped g D p I X n +
        (singleStopped g D p I X n + pairedStopped g D p I X n) +
        ((pairedUnstoppedAt g D p I ref X n + freezingError g D p I ref X n) + Dsq X n)) X α := by
    unfold dsWhat dsWC
    congr 1
    exact funext (fun n => congrArg Complex.ofReal (hsplit n))
  rw [hswap, fourier_add_weight, fourier_add_weight, fourier_add_weight, fourier_add_weight,
    fourier_add_weight, singleStopped_fourier g D p I hI hX, pairStopped_fourier g D p I hI hX]
  simp only [T, E, R, stopped_rectangle_add, sum_add_distrib]

theorem choose_energy_sharp_admissible (H : DirichletLZerosOnLine) (k : ℕ) (hk : 1 ≤ k)
    {t : ℚ} {a : ℝ} (ht : 1 / 8 < (t : ℝ)) (ha : (t : ℝ) < a) (ha' : a < 1 / 6) :
    ∃ p : RangeParams, p.t = (t : ℝ) ∧ p.a = a ∧
      ∀ (g : Grid) (D : Table) (I : ℕ → ℝ × ℝ),
        g.Valid t → D.Valid → SharpSupport I → EnergyAdmissible (sharpWeight g D p.t I) p k := by
  obtain ⟨p, δ, C, hpt, hpa, hδ, hC, hr, _, hsave, hgrid'⟩ := choose_energy_record H k hk ht ha ha'
  have hrp : 64 * p.r ≤ p.a - p.t := by rwa [hpa, hpt]
  have hgrid'' : EnergyGridSaving p k ((p.a - p.t) / 8) δ C := by rwa [hpa, hpt]
  refine ⟨p, hpt, hpa, fun g D I hV hD hI => ?_⟩
  obtain ⟨β, hβ, _⟩ := movingWalls_lt_one g
  obtain ⟨ξ, hξ, _, _, hbudget⟩ := choose_mesh p hδ hsave hβ
  obtain ⟨M⟩ := choose_output_mesh I hξ hI
  have href := M.freezingReference hξ (fun X hX => ⟨(hI X hX).1, (hI X hX).2.2⟩)
  apply energy_admissible_of_frozen g hV D hD p k hk hpt.symm hrp I hI M.reference hξ href
  obtain ⟨d, B, hd, hB, X₁, hX₁, hthin⟩ :=
    frozenFourier_energy_thin hI M g hV D hD p k hpt.symm hrp hC hbudget hgrid''
  obtain ⟨X₂, _, heq⟩ := frozenFourier_eq M hI g D p
  refine ⟨d, B, hd, hB, max X₁ X₂, by omega, fun X hX A hA => ?_⟩
  rw [funext (heq X (by omega))]
  exact hthin X (by omega) A hA

end

end Goldbach.DS6.Pieces
