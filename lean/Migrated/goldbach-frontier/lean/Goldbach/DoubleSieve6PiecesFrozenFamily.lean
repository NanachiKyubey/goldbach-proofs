import Goldbach.DoubleSieve6PiecesFrozenBox
import Goldbach.DoubleSieve6PiecesBareExpansion
import Goldbach.DoubleSieve6PiecesSingleStopped
import Batteries.Tactic.OpenPrivate

/-! Enumerate prefix pairs, mesh intervals, key rectangles and three dyads.
The total outer absolute weight spends the prefix and mesh allowances once. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open DS5Plan (TwoSmoothBox dyad boxSum)
open scoped Classical

noncomputable section

open private sides_card_log from Goldbach.SieveRangePiecesAuxLevel

abbrev FrozenIndex := ((ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)

def OutputMesh.interval {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ) (X j : ℕ) : ℝ × ℝ :=
  if hj : j < M.count X then M.ends X ⟨j, hj⟩ else (0, 0)

def frozenIndexSet {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ) (g : Grid)
    (p : RangeParams) (X : ℕ) : Finset FrozenIndex :=
  ((barePrefixes X p ×ˢ barePrefixes X p) ×ˢ (range (M.count X) ×ˢ rectangleKeys g)) ×ˢ
    (srSides X ×ˢ srSides X ×ˢ srSides X)

def frozenIndexWitness {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ) (g : Grid)
    (p : RangeParams) (X : ℕ) (i : FrozenIndex) : Prop :=
  let (prefixes, label) := i.1
  let out := M.interval X label.1
  ∃ q ∈ undilatedDyad X (prefixes.1 * prefixes.2) i.2.1,
    ∃ u ∈ dyad X i.2.2.1, ∃ v ∈ dyad X i.2.2.2,
      frozenTerm X g p label.2 prefixes.1 prefixes.2 out q u v

def frozenIndices {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ) (g : Grid)
    (p : RangeParams) (X : ℕ) : Finset FrozenIndex :=
  (frozenIndexSet M g p X).filter (frozenIndexWitness M g p X)

def frozenScalar (D : Table) (X : ℕ) (i : FrozenIndex) : ℝ :=
  bareCoefficient D X i.1.1.1 i.1.1.2 * rectangleCoeff D i.1.2.2

def frozenSign (v : ℝ) : ℂ := if 0 ≤ v then 1 else -1

theorem frozenSign_norm (v : ℝ) : ‖frozenSign v‖ = 1 := by unfold frozenSign; split_ifs <;> simp

theorem abs_mul_frozenSign (v : ℝ) : ((|v| : ℝ) : ℂ) * frozenSign v = v := by
  unfold frozenSign
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

def frozenBox {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ) (g : Grid) (D : Table)
    (p : RangeParams) (X : ℕ) (i : FrozenIndex) : TwoSmoothBox :=
  frozenRectangleBox X g p i.1.2.2 i.1.1.1 i.1.1.2 i.2 (M.interval X i.1.2.1)
    (frozenSign (frozenScalar D X i))

def frozenFourier {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ) (g : Grid) (D : Table)
    (p : RangeParams) : TypeSum :=
  fun X α => ∑ i ∈ frozenIndices M g p X, ((|frozenScalar D X i| : ℝ) : ℂ) *
    boxSum X (frozenBox M g D p X i) α

private theorem prefix_count {X : ℕ} (hX : 3 ≤ X) (p : RangeParams) :
    ((barePrefixes X p).card : ℝ) ≤ 2 * x X ^ p.r := by
  have he : barePrefixes X p ⊆ range ⌈x X ^ p.r⌉₊ := by
    intro d hd
    exact mem_range.mpr (Nat.lt_ceil.mpr (mem_filter.mp hd).2.2)
  have hx := SieveRangePieces.one_lt_x hX
  have hr := Real.one_le_rpow hx.le p.r_pos.le
  have hr0 : 0 ≤ x X ^ p.r := zero_le_one.trans hr
  calc
    _ ≤ (⌈x X ^ p.r⌉₊ : ℝ) := Nat.cast_le.mpr ((card_le_card he).trans_eq (card_range _))
    _ ≤ x X ^ p.r + 1 := (Nat.ceil_lt_add_one hr0).le
    _ ≤ _ := by linarith

private theorem frozen_scalar_bound (D : Table) (hD : D.Valid) {X : ℕ} (hX : 3 ≤ X)
    (i : FrozenIndex) :
    |frozenScalar D X i| ≤ 2 * coefficientBudget D * L X := by
  have hl : 0 ≤ Real.log (x X) := Real.log_nonneg (SieveRangePieces.one_lt_x hX).le
  have hscale : (1 : ℝ) ≤ D.scale := by exact_mod_cast (show 1 ≤ D.scale from hD)
  have hlog := (div_le_self hl hscale).trans (SieveRangePieces.log_x_le_L hX)
  have hL := (SieveRangePieces.one_le_L hX).trans' zero_le_one
  have hC := (coefficientBudget_pos D).le
  simp only [frozenScalar, bareCoefficient, abs_mul, abs_of_nonneg (div_nonneg hl (Nat.cast_nonneg _))]
  calc
    _ ≤ L X * 1 * 1 * (2 * coefficientBudget D) := by
      gcongr
      · exact SieveRangePieces.abs_mu_le_one _
      · exact SieveRangePieces.abs_mu_le_one _
      · exact rectangleCoeff_abs_le _ _
    _ = _ := by ring

private theorem frozen_total_weight {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ) (g : Grid)
    (D : Table) (hD : D.Valid) (p : RangeParams) {X : ℕ} (hX : 3 ≤ X) :
    (∑ i ∈ frozenIndices M g p X, |frozenScalar D X i|) ≤
      (192 * coefficientBudget D * (rectangleKeys g).card) * L X ^ 4 * x X ^ (2 * p.r + ξ) := by
  have hx := zero_lt_one.trans (SieveRangePieces.one_lt_x hX)
  have hL := (SieveRangePieces.one_le_L hX).trans' zero_le_one
  have hC := (coefficientBudget_pos D).le
  have hp := prefix_count hX p
  have hm := M.size X hX
  have hs := sides_card_log hX
  have hcard : ((frozenIndices M g p X).card : ℝ) ≤ ((2 * x X ^ p.r) ^ 2 *
      ((3 * x X ^ ξ) * (rectangleKeys g).card)) * (2 * L X) ^ 3 := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    simp only [frozenIndexSet, card_product, card_range, Nat.cast_mul]
    rw [pow_two, pow_succ, pow_two]
    have hmul : 2 * L X * (2 * L X) * (2 * L X) = 2 * L X * (2 * L X * (2 * L X)) := by ring
    rw [hmul]
    gcongr
  calc
    _ ≤ ((frozenIndices M g p X).card : ℝ) * (2 * coefficientBudget D * L X) := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (fun i _ => frozen_scalar_bound D hD hX i :
          ∀ i ∈ frozenIndices M g p X, _)
    _ ≤ (((2 * x X ^ p.r) ^ 2 * ((3 * x X ^ ξ) * (rectangleKeys g).card)) * (2 * L X) ^ 3) *
        (2 * coefficientBudget D * L X) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      push_cast
      have he : x X ^ (p.r * 2) * x X ^ ξ = x X ^ (2 * p.r + ξ) := by
        rw [← Real.rpow_add hx]
        congr 2
        ring
      rw [← he]
      ring

theorem frozenFourier_thin {I : ℕ → ℝ × ℝ} (hI : SharpSupport I) {ξ δ C : ℝ}
    (M : OutputMesh I ξ) (g : Grid) {t : ℚ} (hV : g.Valid t)
    (D : Table) (hD : D.Valid) (p : RangeParams) (ht : (t : ℝ) = p.t)
    (hr : 64 * p.r ≤ p.a - p.t) (hC : 0 < C) (hδ : 4 * p.r + 2 * ξ < δ)
    (hGrid : GridSaving p ((p.a - p.t) / 8) δ C) : Thin (frozenFourier M g D p) p := by
  let γ := (δ - (4 * p.r + 2 * ξ)) / 4
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  let C₁ := 192 * coefficientBudget D * ((rectangleKeys g).card : ℝ)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity [coefficientBudget_pos D]
  obtain ⟨X₀, _, hLog⟩ := ps_log_budget_of C₁ γ 4 hγ
  obtain ⟨X₁, _, hBoxes⟩ := hGrid
  obtain ⟨X₂, _, hShort⟩ := frozenRectangleBox_short g hV p ht hr
  apply thin_of_box_sum p (frozenFourier M g D p) (frozenIndices M g p)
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

end

end Goldbach.DS6.Pieces
