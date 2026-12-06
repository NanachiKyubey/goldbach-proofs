import Goldbach.DoubleSieve5PiecesGrid
import Goldbach.SieveRangePieces
import Goldbach.SieveRangeLevels
import Batteries.Tactic.OpenPrivate

/-! The ordinary Type I estimate for a finite interval expansion of each multiplier. -/

namespace Goldbach.DS5Pieces
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (one_lt_x one_le_L mem_sides_bounds sum_dyadic)
open private sides_card_log interval_norm block_bound from Goldbach.SieveRangePiecesAuxLevel
open private average_squared from Goldbach.SieveRangePieces

structure TypeIInterval where
  lo : ℕ
  hi : ℕ
  weight : ℂ

def typeIPolynomial {ι : Type*} (pieces : ℕ → ℕ → Finset ι)
    (data : ℕ → ℕ → ι → TypeIInterval) (X : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 (Y X), ∑ i ∈ pieces X k, (data X k i).weight *
    ∑ j ∈ Ioc (data X k i).lo (min (data X k i).hi (Y X / k)), e ((k : ℝ) * j * α)

private theorem double_cap {X D k : ℕ} (hD : 0 < D) (hDX : D ≤ X) (hDk : D ≤ k) :
    Y X / k ≤ 3 * (X / D) := by
  have hk := hD.trans_le hDk
  have hd : 1 ≤ X / D := (Nat.le_div_iff_mul_le hD).2 (by simpa using hDX)
  have hx : X < D * (X / D + 1) := by
    have hmod := Nat.mod_lt X hD
    have h := Nat.mod_add_div X D
    rw [Nat.mul_add, Nat.mul_one]
    omega
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hk).2
  have hh : (X / D + 1) * 2 ≤ 3 * (X / D) + 1 := by omega
  calc
    Y X = 2 * X := rfl
    _ < 2 * (D * (X / D + 1)) := Nat.mul_lt_mul_of_pos_left hx (by decide)
    _ = ((X / D + 1) * 2) * D := by ac_rfl
    _ ≤ (3 * (X / D) + 1) * k := Nat.mul_le_mul hh hDk

private theorem scaled_geom {A B : ℕ} (hab : A ≤ 3 * B) (y : ℝ) :
    geomMajorant A y ≤ 3 * geomMajorant B y := by
  have hcap : (A : ℝ) ≤ 3 * (B : ℝ) := by exact_mod_cast hab
  unfold geomMajorant
  split_ifs
  · exact hcap
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    exact min_le_min hcap (le_mul_of_one_le_left (by unfold torusDist; positivity) (by norm_num))

private theorem typeI_interval {X D k : ℕ} (hD : 0 < D) (hDX : D ≤ X) (hDk : D ≤ k)
    (α : ℝ) (part : TypeIInterval) :
    ‖part.weight * ∑ j ∈ Ioc part.lo (min part.hi (Y X / k)), e ((k : ℝ) * j * α)‖ ≤
      ‖part.weight‖ * (3 * geomMajorant (X / D) ((k : ℝ) * α)) := by
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he :
      (∑ j ∈ Ioc part.lo (min part.hi (Y X / k)), e ((k : ℝ) * j * α)) =
        ∑ j ∈ Ioc part.lo (min part.hi (Y X / k)), e ((j : ℝ) * ((k : ℝ) * α)) := by
    refine sum_congr rfl fun j _ => ?_
    congr 1
    ring
  rw [he]
  refine (interval_norm _ _ _ _ ((Nat.sub_le _ _).trans (min_le_right _ _))).trans ?_
  exact scaled_geom (double_cap hD hDX hDk) _

/-- A divisor-bounded list of intervals at each multiplier gives the ordinary
Type I bound on the assigned grid, with the actual lower arc height. -/
theorem ordinary_typeI_level {ι : Type*} (p : DS5Plan.Params) {u : ℝ} (hu : u ≤ 1)
    (pieces : ℕ → ℕ → Finset ι) (data : ℕ → ℕ → ι → TypeIInterval)
    (hbudget : ∀ ε : ℝ, 0 < ε → sr2Eventually fun X =>
      ∀ k ∈ Icc 1 (Y X), (∑ i ∈ pieces X k, ‖(data X k i).weight‖) ≤ x X ^ ε ∧
        (x X ^ u < (k : ℝ) → pieces X k = ∅)) :
    ∀ ε : ℝ, 0 < ε → sr2Eventually fun X =>
      ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
        ‖typeIPolynomial pieces data X (α_k X k)‖ ≤
          x X ^ ε * (x X ^ u + x X / B_k X k) := by
  intro ε hε
  obtain ⟨Xt, _, ht⟩ := hbudget (ε / 2) (half_pos hε)
  obtain ⟨Cb, hCb, hblocks⟩ := ps_multiplier_blocks_of
  obtain ⟨Xb, _, hb⟩ := ps_log_budget_of 8 (1 / 60) 0 (by norm_num)
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of (192 * Cb) (ε / 2) 2 (half_pos hε)
  refine ⟨max 16 (max Xt (max Xb Xl)), by omega, ?_⟩
  intro X hX k _ hk
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  let H := x X ^ u
  let E := x X ^ (ε / 2)
  let β := B_k X k
  let α := α_k X k
  have hHX : H ≤ x X :=
    (Real.rpow_le_rpow_of_exponent_le hx.le hu).trans_eq (Real.rpow_one _)
  have hβ8 : 8 ≤ β := by
    apply le_trans _ hk
    simpa [primeSide_height] using hb X (show Xb ≤ X by omega)
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hnonneg : 0 ≤ H + x X / β := by
    dsimp only [H]
    positivity
  obtain ⟨d, hd, hdl, hdu, hdb⟩ :=
    (sr_second_arc_of X α (chosenArc X k).val (by omega) ((chosenArc X k).property hX3)).2.2
  have hq : 2 ≤ d.q := by
    have h : (2 : ℝ) ≤ d.q := by change β / 4 ≤ (d.q : ℝ) at hdl; linarith
    exact_mod_cast h
  let F := fun n : ℕ => if n ∈ Icc 1 (Y X) then
    ∑ i ∈ pieces X n, (data X n i).weight *
      ∑ j ∈ Ioc (data X n i).lo (min (data X n i).hi (Y X / n)), e ((n : ℝ) * j * α)
    else 0
  have hsupp (n : ℕ) (hn : n ∉ Icc 1 (Y X)) : F n = 0 := if_neg hn
  have hblocks' (D : ℕ) (hD : D ∈ srSides X) :
      ‖∑ n ∈ J_N D, F n‖ ≤ (96 * Cb * L X) * E * (H + x X / β) := by
    have hD0 := (mem_sides_bounds hD).1
    have hC0 : 0 ≤ (96 * Cb * L X) * E := by positivity [one_le_L hX3]
    by_cases hDH : (D : ℝ) ≤ H
    · have hDX : D ≤ X := Nat.cast_le.mp (hDH.trans hHX)
      have hbound (n : ℕ) (hn : n ∈ J_N D) : ‖F n‖ ≤ (3 * E) * geomMajorant (X / D) ((n : ℝ) * α) := by
        by_cases hn' : n ∈ Icc 1 (Y X)
        · simp only [F, if_pos hn']
          have hm := (ht X (show Xt ≤ X by omega) n hn').1
          calc
            _ ≤ ∑ i ∈ pieces X n, ‖(data X n i).weight‖ * (3 * geomMajorant (X / D) ((n : ℝ) * α)) :=
              norm_sum_le_of_le _ fun i _ => typeI_interval hD0 hDX (mem_Ico.mp hn).1 α (data X n i)
            _ = (∑ i ∈ pieces X n, ‖(data X n i).weight‖) *
                (3 * geomMajorant (X / D) ((n : ℝ) * α)) := by rw [sum_mul]
            _ ≤ _ := by
              have hg := TypeI.geomMajorant_nonneg (X / D) ((n : ℝ) * α)
              calc
                _ ≤ E * (3 * geomMajorant (X / D) ((n : ℝ) * α)) :=
                  mul_le_mul_of_nonneg_right hm (mul_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hg)
                _ = _ := by ring
        · rw [hsupp n hn', norm_zero]
          exact mul_nonneg (by positivity) (TypeI.geomMajorant_nonneg _ _)
      calc
        _ ≤ ∑ n ∈ J_N D, (3 * E) * geomMajorant (X / D) ((n : ℝ) * α) := norm_sum_le_of_le _ hbound
        _ ≤ (3 * E) * (32 * Cb * L X * ((D : ℝ) + x X / β)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (block_bound hX3 hD0 hDX hβ1 hd hq hdl hdu hdb hCb hblocks) (by positivity)
        _ = (96 * Cb * L X) * E * ((D : ℝ) + x X / β) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC0
    · have hz : (∑ n ∈ J_N D, F n) = 0 := by
        apply sum_eq_zero
        intro n hn
        by_cases hn' : n ∈ Icc 1 (Y X)
        · have hnH := (lt_of_not_ge hDH).trans_le (Nat.cast_le.mpr (mem_Ico.mp hn).1)
          simp [F, (ht X (show Xt ≤ X by omega) n hn').2 hnH]
        · exact hsupp n hn'
      rw [hz, norm_zero]
      exact mul_nonneg hC0 hnonneg
  have heq : typeIPolynomial pieces data X α = ∑ n ∈ Icc 1 (Y X), F n := by
    exact sum_congr rfl fun _ hn => (if_pos hn).symm
  have hcost : 192 * Cb * L X ^ 2 ≤ E := by
    simpa [abs_of_pos (show 0 < 192 * Cb by positivity)] using hl X (show Xl ≤ X by omega)
  change ‖typeIPolynomial pieces data X α‖ ≤ _
  rw [heq, sum_dyadic X F hsupp]
  calc
    _ ≤ ∑ D ∈ srSides X, (96 * Cb * L X) * E * (H + x X / β) := norm_sum_le_of_le _ hblocks'
    _ ≤ (192 * Cb * L X ^ 2) * E * (H + x X / β) := by
      rw [sum_const, nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_right (sides_card_log hX3)
        (show 0 ≤ (96 * Cb * L X) * E * (H + x X / β) by positivity [one_le_L hX3])
      refine hh.trans_eq ?_
      ring
    _ ≤ (E * E) * (H + x X / β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (by positivity)) hnonneg
    _ = _ := by dsimp only [E, H, β]; rw [← Real.rpow_add hx0, add_halves]

/-- The Type I level need only be strictly below `(1+a)/2`. -/
theorem ordinary_typeI_thin (p : DS5Plan.Params) (T : DS5Plan.TypeSum) {u : ℝ}
    (hu : 2 * u < 1 + p.a)
    (hlevel : ∀ ε : ℝ, 0 < ε → sr2Eventually fun X =>
      ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
        ‖T X p (α_k X k)‖ ≤ x X ^ ε * (x X ^ u + x X / B_k X k)) :
    DS5Plan.Thin T p := by
  let ρ : ℝ := 1 / 60
  let s := min (1 + p.a - 2 * u) (min ρ p.a)
  have ha : 0 < p.a := by have hp := p.gap; norm_num [DS5Plan.theta] at hp; linarith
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
    rw [primeSide_height]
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
    rw [primeSide_height, Real.rpow_neg hx0.le, one_div]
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

end
end Goldbach.DS5Pieces
