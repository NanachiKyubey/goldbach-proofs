import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Order.Interval.Finset.Nat

namespace GoldbachBridge

/-- The sampling points on a geometric grid of logarithmic spacing `1 / (4X)`. -/
noncomputable def mellinGridPoint (X j : ℕ) : ℝ :=
  (X : ℝ) / 2 * Real.exp ((j : ℝ) / (4 * (X : ℝ)))

/-- The logarithmic ceiling selects a grid point at or to the right of `y`. -/
noncomputable def mellinGridIndex (X y : ℕ) : ℕ :=
  ⌈4 * (X : ℝ) * Real.log (2 * (y : ℝ) / (X : ℝ))⌉₊

private theorem exp_le_one_add_twice {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    Real.exp s ≤ 1 + 2 * s := by
  calc
    _ ≤ (2 + s) / (2 - s) := Real.exp_le_two_add_div_two_sub h₀ (by linarith)
    _ ≤ _ := by
      apply (div_le_iff₀ (by linarith : 0 < 2 - s)).2
      nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

theorem mellin_grid_point_bounds {X j : ℕ} (hX : 0 < X) (hj : j ∈ Finset.range (4 * X)) :
    (X : ℝ) / 2 ≤ mellinGridPoint X j ∧ mellinGridPoint X j < 2 * (X : ℝ) := by
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  let s : ℝ := (j : ℝ) / (4 * (X : ℝ))
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s < 1 := by
    apply (div_lt_one (by positivity : 0 < 4 * (X : ℝ))).mpr
    exact_mod_cast Finset.mem_range.mp hj
  have hmin : 1 ≤ Real.exp s := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hs0
  have hmax : Real.exp s ≤ 3 := (exp_le_one_add_twice hs0 hs1.le).trans (by linarith)
  change (X : ℝ) / 2 ≤ (X : ℝ) / 2 * Real.exp s ∧
    (X : ℝ) / 2 * Real.exp s < 2 * (X : ℝ)
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ (X : ℝ) / 2)
  · have h := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ (X : ℝ) / 2)
    linarith only [h, hx]

/-- Every center integer has a sampled grid point in its half-open unit interval. -/
theorem mellin_grid_index_spec {X y : ℕ} (hX : 8 ≤ X)
    (hlo : (X : ℝ) / 2 ≤ (y : ℝ)) (hhi : (y : ℝ) ≤ 3 * (X : ℝ) / 4) :
    mellinGridIndex X y ∈ Finset.range (4 * X) ∧
      (y : ℝ) ≤ mellinGridPoint X (mellinGridIndex X y) ∧
      mellinGridPoint X (mellinGridIndex X y) < (y : ℝ) + 1 := by
  have hX8 : (8 : ℝ) ≤ X := by exact_mod_cast hX
  have hx : 0 < (X : ℝ) := by linarith only [hX8]
  let N : ℝ := 4 * (X : ℝ)
  let r : ℝ := 2 * (y : ℝ) / (X : ℝ)
  let j := mellinGridIndex X y
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; linarith only [hX8]
  have hr1 : 1 ≤ r := by
    apply (le_div_iff₀ hx).2
    linarith only [hlo]
  have hr3 : r ≤ 3 / 2 := by
    apply (div_le_iff₀ hx).2
    linarith only [hhi]
  have hrpos := zero_lt_one.trans_le hr1
  have ht0 := Real.log_nonneg hr1
  have hthalf : Real.log r ≤ 1 / 2 := (Real.log_le_sub_one_of_pos hrpos).trans (by linarith)
  have hjDef : j = ⌈N * Real.log r⌉₊ := rfl
  have hjSmall : j ≤ 2 * X := by
    rw [hjDef, Nat.ceil_le, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ N * (1 / 2) := mul_le_mul_of_nonneg_left hthalf hN.le
      _ = _ := by dsimp [N]; ring
  have htLower : Real.log r ≤ (j : ℝ) / N := by
    apply (le_div_iff₀ hN).2
    rw [mul_comm (Real.log r) N, hjDef]
    exact Nat.le_ceil _
  have htUpper : (j : ℝ) / N < Real.log r + 1 / N := by
    apply (div_lt_iff₀ hN).2
    rw [hjDef, add_mul, div_mul_cancel₀ _ hN.ne', mul_comm (Real.log r) N]
    exact Nat.ceil_lt_add_one (mul_nonneg hN.le ht0)
  have hrebuild : (X : ℝ) / 2 * Real.exp (Real.log r) = (y : ℝ) := by
    rw [Real.exp_log hrpos]
    dsimp [r]
    field_simp [hx.ne']
  refine ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
  · change (y : ℝ) ≤ (X : ℝ) / 2 * Real.exp ((j : ℝ) / N)
    rw [← hrebuild]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htLower) (by positivity)
  · change (X : ℝ) / 2 * Real.exp ((j : ℝ) / N) < (y : ℝ) + 1
    have hstep := exp_le_one_add_twice (one_div_nonneg.mpr hN.le) ((div_le_one hN).mpr hN1)
    calc
      _ < (X : ℝ) / 2 * Real.exp (Real.log r + 1 / N) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr htUpper) (by positivity)
      _ = (y : ℝ) * Real.exp (1 / N) := by rw [Real.exp_add, ← mul_assoc, hrebuild]
      _ ≤ (y : ℝ) * (1 + 2 * (1 / N)) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg y)
      _ = (y : ℝ) + (y : ℝ) / (2 * (X : ℝ)) := by
        dsimp [N]
        field_simp [hx.ne']
        ring
      _ < (y : ℝ) + 1 := by
        have hratio : (y : ℝ) / (2 * (X : ℝ)) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith only [hhi, hx])
        linarith only [hratio]

theorem floor_mellin_grid_point_index_eq {X y : ℕ} (hX : 8 ≤ X)
    (hlo : (X : ℝ) / 2 ≤ (y : ℝ)) (hhi : (y : ℝ) ≤ 3 * (X : ℝ) / 4) :
    ⌊mellinGridPoint X (mellinGridIndex X y)⌋₊ = y := by
  have hs := (mellin_grid_index_spec hX hlo hhi).2
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg y).trans hs.1)).mpr hs

theorem mellin_grid_index_injOn {X : ℕ} (hX : 8 ≤ X) :
    Set.InjOn (mellinGridIndex X)
      {y : ℕ | (X : ℝ) / 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 3 * (X : ℝ) / 4} := by
  intro a ha b hb hab
  have h₁ := floor_mellin_grid_point_index_eq hX ha.1 ha.2
  have h₂ := floor_mellin_grid_point_index_eq hX hb.1 hb.2
  have h := congrArg (fun j => ⌊mellinGridPoint X j⌋₊) hab
  simpa only [h₁, h₂] using h

/-- The multiplicatively enlarged sampling window lies inside `(y, y+H]`
on integer arguments, and its length is at least `H / 8`. -/
theorem mellin_grid_window_spec {X y H : ℕ} (hX : 8 ≤ X)
    (hlo : (X : ℝ) / 2 ≤ (y : ℝ)) (hhi : (y : ℝ) ≤ 3 * (X : ℝ) / 4) (hH : 4 ≤ H) :
    let j := mellinGridIndex X y
    let x := mellinGridPoint X j
    let δ : ℝ := (H : ℝ) / (4 * (X : ℝ))
    j ∈ Finset.range (4 * X) ∧
      (1 + δ) * x ≤ (y : ℝ) + (H : ℝ) ∧ (H : ℝ) / 8 ≤ δ * x ∧
      ∀ q : ℕ, x < (q : ℝ) → (q : ℝ) ≤ (1 + δ) * x → q ∈ Finset.Ioc y (y + H) := by
  let j := mellinGridIndex X y
  let x := mellinGridPoint X j
  let δ : ℝ := (H : ℝ) / (4 * (X : ℝ))
  obtain ⟨hj, hleft, hright⟩ := mellin_grid_index_spec hX hlo hhi
  have hXpos : 0 < X := by omega
  have hxpos : 0 < (X : ℝ) := Nat.cast_pos.mpr hXpos
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hHreal : (4 : ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨hmin, hmax⟩ := mellin_grid_point_bounds hXpos hj
  have hshift : δ * x ≤ (H : ℝ) / 2 := calc
    _ ≤ δ * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hmax.le hδ
    _ = _ := by dsimp [δ]; field_simp [hxpos.ne']; ring
  have hwidth : (H : ℝ) / 8 ≤ δ * x := calc
    _ = δ * ((X : ℝ) / 2) := by dsimp [δ]; field_simp [hxpos.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin hδ
  have htop : (1 + δ) * x ≤ (y : ℝ) + (H : ℝ) := by
    rw [add_mul, one_mul]
    change x < (y : ℝ) + 1 at hright
    linarith only [hright, hshift, hHreal]
  refine ⟨hj, htop, hwidth, ?_⟩
  intro q hl hr
  refine Finset.mem_Ioc.mpr ⟨Nat.cast_lt.mp (hleft.trans_lt hl), ?_⟩
  exact_mod_cast hr.trans htop

theorem mellin_grid_index_int_spec {X : ℕ} {y : ℤ} (hX : 8 ≤ X)
    (hlo : (X : ℝ) / 2 ≤ (y : ℝ)) (hhi : (y : ℝ) ≤ 3 * (X : ℝ) / 4) :
    mellinGridIndex X y.toNat ∈ Finset.range (4 * X) ∧
      (y : ℝ) ≤ mellinGridPoint X (mellinGridIndex X y.toNat) ∧
      mellinGridPoint X (mellinGridIndex X y.toNat) < (y : ℝ) + 1 := by
  have hy0 : 0 ≤ y := by
    exact_mod_cast (show (0 : ℝ) ≤ (y : ℝ) from (by positivity : 0 ≤ (X : ℝ) / 2).trans hlo)
  have hy : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy0
  have hs := mellin_grid_index_spec hX (y := y.toNat) (by rwa [hy]) (by rwa [hy])
  simpa only [hy] using hs

theorem mellin_grid_index_int_injOn {X : ℕ} (hX : 8 ≤ X) :
    Set.InjOn (fun y : ℤ => mellinGridIndex X y.toNat)
      {y : ℤ | (X : ℝ) / 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 3 * (X : ℝ) / 4} := by
  intro a ha b hb hab
  have h₁ := Int.floor_eq_iff.mpr (mellin_grid_index_int_spec hX ha.1 ha.2).2
  have h₂ := Int.floor_eq_iff.mpr (mellin_grid_index_int_spec hX hb.1 hb.2).2
  have h := congrArg (fun j => ⌊mellinGridPoint X j⌋) hab
  simpa only [h₁, h₂] using h

end GoldbachBridge
