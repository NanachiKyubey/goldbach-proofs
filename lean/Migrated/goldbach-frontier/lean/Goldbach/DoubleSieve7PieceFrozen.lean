import Goldbach.DoubleSieve7PieceGrid
import Goldbach.DoubleSieve6PiecesFrozenFamily
import Batteries.Tactic.OpenPrivate

/-! The frozen two-side polynomials at the strict marked-prime cutoff. -/

namespace Goldbach.DS7.Pieces

open Finset DS6 DS6.Pieces DS5Pieces
open DS5Plan (dyad)
open scoped Classical

noncomputable section

open private frozen_total_weight from Goldbach.DoubleSieve6PiecesFrozenFamily

theorem frozenRectangleBox_short (g : DS6.Grid) (hH : 0 < g.denominator)
    (p : RangeParams) {Δ : ℝ} (hΔ : 0 < Δ)
    (hCap : knotExponent g g.shortLimit ≤ 1 / 4 - Δ) (hr : p.r ≤ Δ / 16) :
    sr2Eventually fun X =>
      ∀ (key : ℕ × ℕ × ℕ) (e₁ e₂ : ℕ) (sizes : ℕ × ℕ × ℕ) (out : ℝ × ℝ)
        (q u v : ℕ) (c : ℂ), 0 < e₁ → 0 < e₂ → (e₁ : ℝ) ≤ x X ^ p.r → (e₂ : ℝ) ≤ x X ^ p.r →
        1 < out.1 → out.2 ≤ 2 * x X →
        q ∈ undilatedDyad X (e₁ * e₂) sizes.1 → frozenTerm X g p key e₁ e₂ out q u v →
        (frozenRectangleBox X g p key e₁ e₂ sizes out c).short ≤
          x X ^ (1 / 4 - Δ / 2) := by
  obtain ⟨X₀, hX₀, hshort⟩ := dilated_short_bound p hΔ hr
  refine ⟨X₀, hX₀, fun X hX key e₁ e₂ sizes out q u v c he₁ he₂ hr₁ hr₂ hbase htop hq hF => ?_⟩
  have hb := (below_iff g hH hbase hF.1.pos).mp hF.2.2.1.1
  have hR : out.1 ≤ 2 * x X := hF.2.2.2.2.2.1.1.le.trans
    (hF.2.2.2.2.2.1.2.trans htop)
  have ht0 : 0 ≤ 1 / 4 - Δ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hCap
  have hqcap : (q : ℝ) ≤ (2 * x X) ^ (1 / 4 - Δ) :=
    hb.le.trans ((Real.rpow_le_rpow_of_exponent_le hbase.le hCap).trans
      (Real.rpow_le_rpow (by linarith) hR ht0))
  have hx := zero_lt_one.trans (SieveRangePieces.one_lt_x (hX₀.trans hX))
  have hd := (mem_filter.mp ((mem_undilatedDyad (Nat.mul_pos he₁ he₂)).mp hq)).2.1
  change (sizes.1 : ℝ) ≤ _
  apply hd.trans
  push_cast
  have he : (e₁ : ℝ) * (e₂ : ℝ) ≤ x X ^ (2 * p.r) := by
    rw [show 2 * p.r = p.r + p.r by ring, Real.rpow_add hx]
    exact mul_le_mul hr₁ hr₂ (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul he hqcap (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [mul_comm]
  exact hshort X hX

theorem frozenFourier_thin {I : ℕ → ℝ × ℝ} (hI : SharpSupport I) {ξ Δ δ C : ℝ}
    (M : OutputMesh I ξ) (g : DS6.Grid) (hH : 0 < g.denominator)
    (D : Table) (hD : D.Valid) (p : RangeParams) (hΔ : 0 < Δ)
    (hCap : knotExponent g g.shortLimit ≤ 1 / 4 - Δ) (hr : p.r ≤ Δ / 16)
    (hC : 0 < C) (hδ : 4 * p.r + 2 * ξ < δ)
    (hGrid : GridSaving p (Δ / 2) δ C) : Thin (frozenFourier M g D p) p := by
  let γ := (δ - (4 * p.r + 2 * ξ)) / 4
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  let C₁ := 192 * coefficientBudget D * ((rectangleKeys g).card : ℝ)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity [coefficientBudget_pos D]
  obtain ⟨X₀, _, hLog⟩ := ps_log_budget_of C₁ γ 4 hγ
  obtain ⟨X₁, _, hBoxes⟩ := hGrid
  obtain ⟨X₂, _, hShort⟩ := frozenRectangleBox_short g hH p hΔ hCap hr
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

end Goldbach.DS7.Pieces
