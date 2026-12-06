import Goldbach.DoubleSieve5ProfilesAuxCells
import Goldbach.DoubleSieve5ProfilesAuxRamp

/-! The ordered prime-box weights and their continuous profiles use the same coefficients. -/

namespace Goldbach.DS5Profile

open Finset DS5Plan
open scoped Classical

noncomputable section

/-- Original fine cells cover the exponent interval `[0,2)`. -/
abbrev FineBox (k : ℕ) := Fin k → Fin (2 * mesh)

def positiveScore {k : ℕ} (neg : Bool) (g : Layout) (τ : Table) (y : Fin k → ℝ) : ℝ :=
  max 0 (if neg then -(score g τ y) else score g τ y)

def boxShare {k : ℕ} (neg : Bool) (g : Layout) (τ : Table) (j : FineBox k) : ℝ :=
  fineCoefficient g (positiveScore neg g τ) fun i => (j i).val

theorem boxShare_bounds {k : ℕ} (hk : k ≤ 7) (neg : Bool) (g : Layout) {τ : Table}
    (hτ : TableOK τ) (j : FineBox k) : 0 ≤ boxShare neg g τ j ∧ boxShare neg g τ j ≤ 10 ^ 5 := by
  apply fineCoefficient_bounds
  intro y
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  have h := score_abs_le_surcharge hk g hτ y
  split_ifs
  · exact (neg_le_abs _).trans h
  · exact (le_abs_self _).trans h

def clippedBox {k : ℕ} (z : ℝ) (j : FineBox k) : List (ℝ × ℝ) :=
  List.ofFn fun i => (max (cellLo (j i).val) z, max (cellHi (j i).val) z)

def movingCutoff (g : Layout) (X : ℕ) : ℝ :=
  Real.log (sr2Z (Y X) g.cutoff : ℝ) / Real.log (x X)

/-- When the cutoff is above the cell, the resulting continuous interval is degenerate. -/
def continuousBox {k : ℕ} (g : Layout) (X : ℕ) (j : FineBox k) : List (ℝ × ℝ) :=
  physicalBox (x X) (clippedBox (movingCutoff g X) j)

/-- Atomic cells are half-open on the original mesh, with an inclusive rough cutoff. -/
def primeBoxAtom {k : ℕ} (g : Layout) (X n : ℕ) (j : FineBox k) : ℕ :=
  ((univ : Finset (Fin k → Fin (Y X + 1))).filter fun p =>
    (∏ i, (p i).val) = n ∧ ∀ i,
      (p i).val.Prime ∧ sr2Z (Y X) g.cutoff ≤ (p i).val ∧
      Real.log ((p i).val : ℝ) / Real.log (x X) ∈ Set.Ico (cellLo (j i).val) (cellHi (j i).val)).card

def positiveUndeleted (neg : Bool) (g : Layout) (τ : Table) (w : DSWeight) : DSWeight :=
  fun X n => w X n * Real.log (x X) * ∑ k ∈ Icc 1 6,
    (1 / ((k + 1).factorial : ℝ)) * ∑ j : FineBox (k + 1),
      boxShare neg g τ j * primeBoxAtom g X n j

def positiveWeight (neg : Bool) (g : Layout) (τ : Table) (w : DSWeight) : DSWeight :=
  fun X n => if Squarefree n then positiveUndeleted neg g τ w X n else 0

def positiveProfile (neg : Bool) (g : Layout) (τ : Table) (w : DSWeight) : DSWeight :=
  fun X n => w X n * Real.log (x X) * ∑ k ∈ Icc 1 6,
    (1 / ((k + 1).factorial : ℝ)) * ∑ j : FineBox (k + 1),
      boxShare neg g τ j *
        (DSBox.cont (continuousBox g X j) n - DSBox.cont (continuousBox g X j) (↑(n - 1 : ℕ)))

/-- The exact sum of limiting slices of the original cells, with the factorial for labelled tuples. -/
def limitingBoxMass (neg : Bool) (g : Layout) (τ : Table) : ℝ :=
  ∑ k ∈ Icc 1 6, (1 / ((k + 1).factorial : ℝ)) * ∑ j : FineBox (k + 1),
    boxShare neg g τ j * sliceDensity (clippedBox g.cutoff j) 1

def leftPositiveWeight (τ : Table) := positiveWeight false leftLayout τ rampLeft
def rightPositiveWeight (τ : Table) := positiveWeight true rightLayout τ rampRight
def leftPositiveProfile (τ : Table) := positiveProfile false leftLayout τ rampLeft
def rightPositiveProfile (τ : Table) := positiveProfile true rightLayout τ rampRight

private theorem clippedBox_pos {k : ℕ} {z : ℝ} (hz : 0 < z) (j : FineBox k) :
    ∀ ab ∈ clippedBox z j, 0 < ab.1 ∧ ab.1 ≤ ab.2 := by
  intro ab hab
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hab
  dsimp only
  have hm : (0 : ℝ) < mesh := by norm_num [mesh]
  have hb : cellLo (j i).val ≤ cellHi (j i).val := by
    unfold cellLo cellHi
    push_cast
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hm.le
  exact ⟨hz.trans_le (le_max_right ..), max_le_max_right z hb⟩

theorem limitingBoxMass_nonneg {g : Layout} {τ : Table} (ht : 0 < g.cutoff) (hτ : TableOK τ) (neg : Bool) :
    0 ≤ limitingBoxMass neg g τ := by
  unfold limitingBoxMass
  refine sum_nonneg fun k hk => mul_nonneg (by positivity) (sum_nonneg fun j _ => ?_)
  have hk' : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
  exact mul_nonneg (boxShare_bounds hk' neg g hτ j).1 (sliceDensity_nonneg (clippedBox_pos ht j) 1)

theorem positiveWeight_nonneg {g : Layout} {τ : Table} (hτ : TableOK τ) (neg : Bool)
    {w : DSWeight} (hw : ∀ X n, 0 ≤ w X n) (X n : ℕ) :
    0 ≤ positiveWeight neg g τ w X n := by
  unfold positiveWeight positiveUndeleted
  split_ifs
  · refine mul_nonneg (mul_nonneg (hw X n) (Real.log_natCast_nonneg _))
      (sum_nonneg fun k hk => mul_nonneg (by positivity) (sum_nonneg fun j _ => ?_))
    have hk' : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
    exact mul_nonneg (boxShare_bounds hk' neg g hτ j).1 (Nat.cast_nonneg _)
  · exact le_rfl

theorem positiveWeight_eq_zero {g : Layout} {τ : Table} {neg : Bool} {w : DSWeight} {X n : ℕ}
    (h : w X n = 0 ∨ ¬Squarefree n) : positiveWeight neg g τ w X n = 0 := by
  rcases h with hw | hs
  · simp [positiveWeight, positiveUndeleted, hw]
  · simp [positiveWeight, hs]

theorem positiveProfile_nonneg {g : Layout} {τ : Table} (ht : 0 < g.cutoff) (hτ : TableOK τ) (neg : Bool)
    {w : DSWeight} (hw : ∀ X n, 0 ≤ w X n) {X : ℕ} (hX : 1 < X) (n : ℕ) :
    0 ≤ positiveProfile neg g τ w X n := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hy : 1 < x (Y X) := Nat.one_lt_cast.mpr (by unfold Y; omega)
  have hz : 1 < (sr2Z (Y X) g.cutoff : ℝ) := (Real.one_lt_rpow hy ht).trans_le (Nat.le_ceil _)
  have hcut : 0 < movingCutoff g X := div_pos (Real.log_pos hz) (Real.log_pos hx)
  unfold positiveProfile
  refine mul_nonneg (mul_nonneg (hw X n) (Real.log_natCast_nonneg _))
    (sum_nonneg fun k hk => mul_nonneg (by positivity) (sum_nonneg fun j _ => ?_))
  have hk' : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
  have hbox (p : ℝ × ℝ) (hp : p ∈ continuousBox g X j) : 1 < p.1 ∧ p.1 ≤ p.2 := by
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hpos, hle⟩ := clippedBox_pos hcut j ab hab
    exact ⟨Real.one_lt_rpow hx hpos, Real.rpow_le_rpow_of_exponent_le hx.le hle⟩
  exact mul_nonneg (boxShare_bounds hk' neg g hτ j).1
    (sub_nonneg.mpr ((DSBox.cont_props hbox).1 (Nat.cast_le.mpr (Nat.sub_le ..))))

end

end Goldbach.DS5Profile
