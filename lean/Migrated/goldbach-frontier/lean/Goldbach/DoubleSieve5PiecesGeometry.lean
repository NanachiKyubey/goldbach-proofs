import Goldbach.DoubleSieve5PiecesPrefix
import Goldbach.DoubleSieve5PiecesGrid
import Goldbach.DoubleSieve5PiecesIntervals

/-! The length window for DS5 stopped rectangles and the ordinary divisor cutoff. -/

namespace Goldbach.DS5Pieces
open Finset DS5Plan
open scoped Classical
noncomputable section

open SieveRangePieces (one_lt_x mem_sides_bounds)

theorem cutoff_bounds {g : Layout} (hg : g = leftLayout ∨ g = rightLayout) :
    1 / 8 < g.cutoff ∧ g.cutoff ≤ theta := by
  rcases hg with rfl | rfl <;> norm_num [Layout.cutoff, leftLayout, rightLayout, theta]

/-- The physical cutoff is at `2X`, so a stopped prime gives the fixed factor `2^cutoff`. -/
theorem crossing_size {X s : ℕ} (hX : 3 ≤ X) (p : Params) (g : Layout)
    (hs : firstCrossing (sr2Z (Y X) g.cutoff) (x X ^ p.r) s) :
    (s : ℝ) < (2 : ℝ) ^ g.cutoff * x X ^ (g.cutoff + p.r) := by
  have hx := one_lt_x hX
  have hx0 := zero_lt_one.trans hx
  have hD := Real.one_lt_rpow hx p.r_pos
  have hp := Nat.minFac_prime (firstCrossing_ne_one hD hs)
  have hmin : (s.minFac : ℝ) < x (Y X) ^ g.cutoff :=
    Nat.lt_ceil.mp (hs.1.2.2 _ (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd s, hs.1.1.ne'⟩))
  have hY : x (Y X) = 2 * x X := by simp [x, Y]
  have heq : (s : ℝ) = ((s / s.minFac : ℕ) : ℝ) * s.minFac := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.minFac_dvd s)).symm
  calc
    _ < x X ^ p.r * (x (Y X) ^ g.cutoff) := by
      rw [heq]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hs.2.2.le hmin (Nat.cast_nonneg _)
        (Real.rpow_pos_of_pos hx0 _)
    _ = _ := by
      rw [hY, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le]
      rw [mul_left_comm, ← Real.rpow_add hx0, add_comm p.r]

/-- All stopped dyads that can meet either physical support or the core support. -/
def stoppedBoxes (g : Layout) : Boxes := fun X p =>
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ k ∈ J_N b.1, ∃ s ∈ J_N b.2,
      firstCrossing (sr2Z (Y X) g.cutoff) (x X ^ p.r) s ∧
        x X / 8 < ((k * s : ℕ) : ℝ) ∧ k * s ≤ Y X

theorem stoppedBoxes_dim {g : Layout} (hg : g = leftLayout ∨ g = rightLayout) (p : Params) :
    BoxDim (stoppedBoxes g) p := by
  let t := g.cutoff
  let closing := srLambda p.primeSide
  have hclosing : closing = p.r / 10 := primeSide_lambda p
  have ht := (cutoff_bounds hg).2
  have hgap : 0 < p.a - closing - (t + p.r) := by
    change t ≤ theta at ht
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
      (stoppedBoxes g X p).card ≤ (srSides X ×ˢ srSides X).card := card_filter_le _ _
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
    have hstop_hi := (crossing_size hX3 p g hstop).trans_le cap
    have hM2 : 2 ≤ b.1 := by
      by_contra! h
      have hk1 : k = 1 := by omega
      rw [hk1, one_mul] at hmin
      exact hmin.not_ge (hstop_hi.le.trans cap')
    have hNs' : (b.2 : ℝ) ≤ s := Nat.cast_le.mpr hNs
    have hs2' : (s : ℝ) < 2 * b.2 := by exact_mod_cast hs2
    exact ⟨hM2, hN0, (Nat.mul_le_mul hMk hNs).trans hmax,
      by linarith only [hstop.2.1, hs2'], hNs'.trans hstop_hi.le⟩

/-- The old mark gate in the frozen score is a strict bound on the marked divisor. -/
theorem old_gate_iff {g : Layout} (hg : g = leftLayout ∨ g = rightLayout)
    {n d : ℕ} (hn : 1 < n) (hd : 1 ≤ d) :
    2 * g.floor (Real.log d / Real.log n) < g.H + g.L₀ ↔
      (d : ℝ) < (n : ℝ) ^ ((1 + g.cutoff) / 2) := by
  have hH : 0 < (g.H : ℝ) := by rcases hg with rfl | rfl <;> norm_num [leftLayout, rightLayout]
  have hU : 2 * g.U = g.H + g.L₀ := by
    rcases hg with rfl | rfl <;> norm_num [Layout.U, leftLayout, rightLayout]
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_pos hn'
  have hz : 0 ≤ (g.H : ℝ) * (Real.log d / Real.log n) :=
    mul_nonneg hH.le (div_nonneg (Real.log_natCast_nonneg _) hlog.le)
  have he : (g.U : ℝ) / g.H = (1 + g.cutoff) / 2 := by
    rcases hg with rfl | rfl <;> norm_num [Layout.U, Layout.cutoff, leftLayout, rightLayout]
  rw [← hU, Nat.mul_lt_mul_left (by decide : 0 < (2 : ℕ)), Layout.floor, Nat.floor_lt hz,
    mul_comm (g.H : ℝ), ← lt_div_iff₀ hH, he, div_lt_iff₀ hlog,
    Real.lt_rpow_iff_log_lt (Nat.cast_pos.mpr hd) (zero_lt_one.trans hn')]

/-- A nonempty frozen box on a physical support has the uniform comparability
constant `64`, including when a cofactor equals one. -/
theorem fixedBox_of_witness {X n v w : ℕ} (b : TwoSmoothBox)
    (hs : 1 ≤ b.short) (hl : 1 ≤ b.left) (hr : 1 ≤ b.right)
    (hn : n ∈ dyad X b.short) (hv : v ∈ dyad X b.left) (hw : w ∈ dyad X b.right)
    (hprod₁ : x X / 8 ≤ ((n * v * w : ℕ) : ℝ)) (hprod₂ : n * v * w ≤ Y X)
    (hN : ∃ l h : ℝ, b.nCut = Set.Ioc l h) (hV : ∃ l h : ℝ, b.vCut = Set.Ioc l h)
    (hW : ∃ l h : ℝ, b.wCut = Set.Ioc l h)
    (hcut : ∃ l h : ℝ, x X / 8 ≤ l ∧ h ≤ 2 * x X ∧ b.productCut = Set.Ioc l h) :
    FixedBox X b 64 := by
  obtain ⟨_, hn₁, hn₂⟩ := mem_filter.mp hn
  obtain ⟨_, hv₁, hv₂⟩ := mem_filter.mp hv
  obtain ⟨_, hw₁, hw₂⟩ := mem_filter.mp hw
  have hlow : b.short * b.left * b.right ≤ ((n * v * w : ℕ) : ℝ) := by
    push_cast
    gcongr
  have hhigh : ((n * v * w : ℕ) : ℝ) < 8 * (b.short * b.left * b.right) := by
    push_cast
    calc
      _ ≤ (2 * b.short) * (2 * b.left) * (w : ℝ) := by gcongr
      _ < (2 * b.short) * (2 * b.left) * (2 * b.right) :=
        mul_lt_mul_of_pos_left hw₂ (by positivity)
      _ = _ := by ring
  have hmax : ((n * v * w : ℕ) : ℝ) ≤ 2 * x X := by
    have hh : ((n * v * w : ℕ) : ℝ) ≤ (Y X : ℝ) := Nat.cast_le.mpr hprod₂
    simpa only [Y, x, Nat.cast_mul, Nat.cast_ofNat] using hh
  exact ⟨hs, hl, hr, by linarith, by linarith [Nat.cast_nonneg (α := ℝ) X], hN, hV, hW, hcut⟩

/-- The actual dyadic short length is bounded by its dilated prime atom.
Fixed scale factors are absorbed using the strict admitted-cell slack. -/
theorem admitted_dilated_short_bound {g : Layout} (hg : g = leftLayout ∨ g = rightLayout)
    (p : Params) (hcap : p.r ≤ 1 / 10 ^ 10) :
    sr2Eventually fun X => ∀ (b l d : ℕ), g.admit b →
      (l : ℝ) ≤ x X ^ (2 * p.r) →
      (d : ℝ) ≤ (2 * x X) ^ (((b + 1 : ℕ) : ℝ) / g.H) →
      ((l * d : ℕ) : ℝ) ≤ x X ^ (1 / 8 + p.a / 4 - 1 / 1200) := by
  let u := 1 / 8 + theta / 4 - (1 / 600 : ℝ)
  let v := 1 / 8 + p.a / 4 - (1 / 1200 : ℝ)
  have hgap : 0 < v - (2 * p.r + u) := by
    unfold u v
    norm_num at hcap
    linarith [p.gap]
  obtain ⟨X₀, hX₀, hbound⟩ := ps_log_budget_of ((2 : ℝ) ^ u) (v - (2 * p.r + u)) 0 hgap
  refine ⟨X₀, hX₀, fun X hX b l d hb hl hd => ?_⟩
  have hx := one_lt_x (hX₀.trans hX)
  have hx0 := zero_lt_one.trans hx
  have hd' : (d : ℝ) ≤ (2 * x X) ^ u :=
    hd.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (admitted_prime_endpoint hg hb))
  have hcost : (2 : ℝ) ^ u ≤ x X ^ (v - (2 * p.r + u)) := by
    simpa [abs_of_nonneg (show 0 ≤ (2 : ℝ) ^ u by positivity)] using hbound X hX
  calc
    _ ≤ x X ^ (2 * p.r) * (2 * x X) ^ u := by
      rw [Nat.cast_mul]
      exact mul_le_mul hl hd' (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ u * x X ^ (2 * p.r + u) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx0.le, mul_left_comm, ← Real.rpow_add hx0]
    _ ≤ x X ^ (v - (2 * p.r + u)) * x X ^ (2 * p.r + u) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0, sub_add_cancel]

end
end Goldbach.DS5Pieces
