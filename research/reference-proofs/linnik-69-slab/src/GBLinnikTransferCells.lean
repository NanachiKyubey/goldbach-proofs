import GBLinnikTransferEvents
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace GBLinnikTransfer
open MeasureTheory

/-- One binary cylinder of depth `D` in the half-open partition of the circle. -/
noncomputable def cell (D : ℕ) (k : ℤ) : Set ℝ :=
  Set.Ico (k/(2:ℝ)^D) ((k+1:ℤ)/(2:ℝ)^D)

theorem mem_cell_floor (D : ℕ) (k : ℤ) (x : ℝ) :
    x ∈ cell D k ↔ ⌊(2:ℝ)^D*x⌋ = k := by
  have hp : 0 < (2:ℝ)^D := by positivity
  rw [Int.floor_eq_iff]
  change (k:ℝ)/(2:ℝ)^D ≤ x ∧ x < ((k+1:ℤ):ℝ)/(2:ℝ)^D ↔ _
  rw [div_le_iff₀ hp, lt_div_iff₀ hp, Int.cast_add, Int.cast_one, mul_comm x]

theorem cell_measure (D : ℕ) (k : ℤ) :
    volume.real (cell D k) = 1/(2:ℝ)^D := by
  unfold cell Measure.real
  rw [Real.volume_Ico, Int.cast_add, Int.cast_one]
  rw [← sub_div, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]

/-- Every floor index of depth `d ≤ D` is constant on a full depth-`D` cell. -/
theorem floor_index_on_cell {D d : ℕ} (hd : d ≤ D) {k : ℤ} {x : ℝ}
    (hx : x ∈ cell D k) :
    ⌊(2:ℝ)^d*x⌋ = k/(2:ℤ)^(D-d) := by
  have hfull := (mem_cell_floor D k x).mp hx
  have hpow : (2:ℝ)^D = (2:ℝ)^d*(2:ℝ)^(D-d) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  have hp : (0:ℤ) < (2:ℤ)^(D-d) := by positivity
  rw [← hfull, hpow]
  have hcast : (((2:ℤ)^(D-d):ℤ):ℝ) = (2:ℝ)^(D-d) := by push_cast; rfl
  rw [← hcast, mul_right_comm]
  exact (Int.mul_cast_floor_div_cancel_of_pos hp _).symm

/-- Closed form of every visited window on a full cylinder.
All transfer weights and exclusion tests depending on these indices therefore
have fixed values on that cylinder. -/
theorem window_on_cell {D B j : ℕ} (hj : B+j ≤ D) {k : ℤ} {x : ℝ}
    (hx : x ∈ cell D k) :
    window B ((2:ℝ)^j*x) = (k/(2:ℤ)^(D-(B+j)))%(2:ℤ)^B := by
  rw [window_eq_emod, ← mul_assoc, ← pow_add, floor_index_on_cell hj hx]

/-- Integrate any valid nonnegative cell envelope, including an envelope set to zero
only on excluded dyadic cells. No statistical independence is assumed. -/
theorem integrate_cell_envelope (D : ℕ) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ico 0 1) (f : ℝ → ℝ) (bound : ℕ → ℝ)
    (hI : Integrable f (volume.restrict s))
    (hn : ∀ k < 2^D, 0 ≤ bound k)
    (hf : ∀ x ∈ s, ∀ (k : ℕ) (_ : k < 2^D), x ∈ cell D k → f x ≤ bound k) :
    (∫ x in s, f x) ≤ (∑ k ∈ Finset.range (2^D), bound k) / (2:ℝ)^D := by
  classical
  let I := fun (k : ℕ) => (cell D k).indicator (fun _ : ℝ => bound k)
  let μ : Measure ℝ := volume.restrict s
  have : IsFiniteMeasure μ := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsub).trans_lt (by simp [Real.volume_Ico])
  have hInt (k : ℕ) (_ : k ∈ Finset.range (2^D)) : Integrable (I k) μ :=
    (integrable_const (bound k)).indicator measurableSet_Ico
  have hm : (∫ x, f x ∂μ) ≤ ∫ x, ∑ k ∈ Finset.range (2^D), I k x ∂μ := by
    apply integral_mono_ae hI (integrable_finsetSum _ hInt)
    change ∀ᵐ x ∂volume.restrict s, _
    rw [ae_restrict_iff' hs]
    apply Filter.Eventually.of_forall
    intro x hx
    let j : ℤ := ⌊(2:ℝ)^D*x⌋
    have h0 : 0 ≤ j := Int.floor_nonneg.mpr (mul_nonneg (by positivity) (hsub hx).1)
    have h1 : j < (2:ℤ)^D := by
      apply Int.floor_lt.mpr
      have hh := mul_lt_mul_of_pos_left (hsub hx).2 (show 0 < (2:ℝ)^D by positivity)
      push_cast
      simpa using hh
    let k := j.toNat
    have hk : (k:ℤ) = j := Int.toNat_of_nonneg h0
    have hk' : k < 2^D := by exact_mod_cast (show (k:ℤ) < ((2^D:ℕ):ℤ) by simp [hk, h1])
    have hc : x ∈ cell D k := (mem_cell_floor D _ x).mpr hk.symm
    calc
      f x ≤ bound k := hf x hx k hk' hc
      _ = I k x := by simp [I, hc]
      _ ≤ ∑ k ∈ Finset.range (2^D), I k x := by
        apply Finset.single_le_sum (f := fun i => I i x) ?_ (Finset.mem_range.mpr hk')
        intro a ha
        unfold I
        rw [Set.indicator_apply]
        split_ifs <;> simp [hn a (Finset.mem_range.mp ha)]
  rw [integral_finsetSum _ hInt] at hm
  refine hm.trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro k hk
  unfold I
  rw [integral_indicator (show MeasurableSet (cell D k) from measurableSet_Ico), setIntegral_const, smul_eq_mul, mul_comm]
  have hv : μ.real (cell D k) ≤ volume.real (cell D k) := by
    apply ENNReal.toReal_mono
    · rw [cell, Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    · exact Measure.restrict_le_self _
  rw [cell_measure] at hv
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hv (hn k (Finset.mem_range.mp hk))

#print axioms integrate_cell_envelope
#print axioms cell_measure
#print axioms window_on_cell

end GBLinnikTransfer
