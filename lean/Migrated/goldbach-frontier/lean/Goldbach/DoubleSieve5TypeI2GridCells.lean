import Goldbach.DoubleSieve5Defs
import Goldbach.SieveRangeLevelsAuxFourier
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Goldbach.DoubleSieve5TypeI2Grid

open Finset Set MeasureTheory Function
open scoped Classical

noncomputable section

open DS5Plan

def cell (X k : ℕ) : Set ℝ := Set.Ico (α_k X k) (α_k X (k + 1))

private def cellIndex (X : ℕ) (α : ℝ) : ℕ := ⌊(P X : ℝ) * α⌋₊

theorem grid_size (X : ℕ) : 16 * x X ^ (2 : ℕ) ≤ (P X : ℝ) := by
  simp [P, x]

theorem cell_distance {X k : ℕ} {α : ℝ} (h : α ∈ cell X k) :
    |α - α_k X k| ≤ 1 / (P X : ℝ) := by
  have hp := SieveRangeLevels.P_pos X
  have hup : α_k X (k + 1) = α_k X k + 1 / (P X : ℝ) := by
    simp only [α_k, gridPoint, Nat.cast_add, Nat.cast_one, add_div]
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  have hh := h.2
  rw [hup] at hh
  linarith

theorem cell_subset {X k : ℕ} (hk : k ∈ grid (P X)) :
    cell X k ⊆ Set.Ico (0 : ℝ) 1 := by
  have hp := SieveRangeLevels.P_pos X
  have hkn := Finset.mem_range.mp hk
  intro α h
  refine ⟨(by unfold α_k gridPoint; positivity : 0 ≤ α_k X k).trans h.1, h.2.trans_le ?_⟩
  exact (div_le_iff₀ hp).2 (by rw [one_mul]; exact_mod_cast (show k + 1 ≤ P X by omega))

private theorem cellIndex_eq {X k : ℕ} {α : ℝ} (h : α ∈ cell X k) : cellIndex X α = k := by
  have hp := SieveRangeLevels.P_pos X
  have hlo : (k : ℝ) ≤ (P X : ℝ) * α := by
    have hh : (k : ℝ) / (P X : ℝ) ≤ α := h.1
    simpa [mul_comm] using (div_le_iff₀ hp).mp hh
  have hhi : (P X : ℝ) * α < (k : ℝ) + 1 := by
    have hh : α < ((k + 1 : ℕ) : ℝ) / (P X : ℝ) := h.2
    simpa [mul_comm] using (lt_div_iff₀ hp).mp hh
  exact (Nat.floor_eq_iff (Nat.cast_nonneg k |>.trans hlo)).2 ⟨hlo, hhi⟩

theorem cell_pairwise (X : ℕ) : Pairwise (Disjoint on cell X) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro α hk hl
  exact hkl ((cellIndex_eq hk).symm.trans (cellIndex_eq hl))

private theorem cellIndex_mem {X : ℕ} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    cellIndex X α ∈ grid (P X) ∧ α ∈ cell X (cellIndex X α) := by
  have hp := SieveRangeLevels.P_pos X
  have hlo := Nat.floor_le (mul_nonneg hp.le hα.1)
  have hhi := Nat.lt_floor_add_one ((P X : ℝ) * α)
  refine ⟨Finset.mem_range.mpr ?_, ⟨?_, ?_⟩⟩
  · have hc : ((cellIndex X α : ℕ) : ℝ) < (P X : ℝ) :=
      hlo.trans_lt (by simpa using (mul_lt_mul_of_pos_left hα.2 hp))
    exact_mod_cast hc
  · exact (div_le_iff₀ hp).2 (by simpa [cellIndex, mul_comm] using hlo)
  · exact (lt_div_iff₀ hp).2 (by simpa [cellIndex, mul_comm] using hhi)

/-- Keep the rational centre of the chosen grid arc and move only its offset. -/
def cellArc (X k : ℕ) (α : ℝ) : ArcData :=
  let d := (chosenArc X k).val
  ⟨d.q, d.num % d.q, d.β + (α - α_k X k), d.shift + (d.num / d.q : ℕ)⟩

def gridArc (X : ℕ) (α : ℝ) : ArcData := cellArc X (cellIndex X α) α

theorem gridArc_eq {X k : ℕ} {α : ℝ} (h : α ∈ cell X k) :
    gridArc X α = cellArc X k α := by rw [gridArc, cellIndex_eq h]

private theorem q_le_sqrt {X q : ℕ} (hq : q ≤ Q X) :
    (q : ℝ) ≤ Real.sqrt (x X) :=
  (Nat.cast_le.mpr hq).trans (Nat.floor_le (Real.sqrt_nonneg _))

theorem cellArc_wide {X k : ℕ} (hX : 3 ≤ X) {α : ℝ} (hα : α ∈ cell X k) :
    ArcWide X α (cellArc X k α) := by
  let d := (chosenArc X k).val
  obtain ⟨hq, hqQ, hcop, hβ, heq⟩ := (chosenArc X k).property hX
  have hqR : (0 : ℝ) < d.q := by exact_mod_cast (show 0 < d.q from hq)
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hs := Real.sqrt_pos.mpr hx₀
  have hQ : Real.sqrt (x X) ≤ (Q X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hqS := q_le_sqrt hqQ
  have hprod : (d.q : ℝ) * Real.sqrt (x X) ≤ x X :=
    (mul_le_mul_of_nonneg_right hqS hs.le).trans_eq (Real.mul_self_sqrt hx₀.le)
  have hPX : x X ≤ (P X : ℝ) := by nlinarith only [grid_size X, hx, sq_nonneg (x X - 1)]
  have hβ' : |d.β| ≤ 1 / ((d.q : ℝ) * Real.sqrt (x X)) := by
    refine hβ.trans (one_div_le_one_div_of_le (mul_pos hqR hs) ?_)
    rw [mul_comm ((Q X : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left hQ hqR.le
  have hdist : |α - α_k X k| ≤ 1 / ((d.q : ℝ) * Real.sqrt (x X)) :=
    (cell_distance hα).trans (one_div_le_one_div_of_le (mul_pos hqR hs) (hprod.trans hPX))
  have hsplit : ((d.num % d.q : ℕ) : ℝ) + (d.q : ℝ) * ((d.num / d.q : ℕ) : ℝ) = d.num := by
    exact_mod_cast Nat.mod_add_div d.num d.q
  refine ⟨hq, hqQ, Nat.mod_lt _ hq, ?_, ?_, ?_⟩
  · change (d.num % d.q).Coprime d.q
    change d.num.gcd d.q = 1 at hcop
    rw [Nat.Coprime, ← Nat.gcd_rec]
    simpa only [Nat.gcd_comm d.q d.num] using hcop
  · change |d.β + (α - α_k X k)| ≤ 2 / ((d.q : ℝ) * Real.sqrt (x X))
    calc
      _ ≤ |d.β| + |α - α_k X k| := abs_add_le _ _
      _ ≤ _ := (add_le_add hβ' hdist).trans_eq (by ring)
  · have hr : (d.num : ℝ) / d.q =
        ((d.num % d.q : ℕ) : ℝ) / d.q + ((d.num / d.q : ℕ) : ℝ) := by
      calc
        _ = (((d.num % d.q : ℕ) : ℝ) + (d.q : ℝ) * ((d.num / d.q : ℕ) : ℝ)) / d.q :=
          congrArg (fun t : ℝ => t / d.q) hsplit.symm
        _ = _ := by rw [add_div, mul_div_cancel_left₀ _ hqR.ne']
    change α = ((d.num % d.q : ℕ) : ℝ) / d.q + (d.β + (α - α_k X k)) +
      ((d.shift + (d.num / d.q : ℕ) : ℤ) : ℝ)
    rw [Int.cast_add, Int.cast_natCast]
    change α_k X k = (d.num : ℝ) / d.q + d.β + (d.shift : ℝ) at heq
    linarith only [heq, hr]

theorem gridArc_wide {X : ℕ} (hX : 3 ≤ X) (α : ℝ) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ArcWide X α (gridArc X α) :=
  cellArc_wide hX (cellIndex_mem hα).2

theorem cellArc_height {X k : ℕ} (hX : 3 ≤ X) {α : ℝ} (hα : α ∈ cell X k) :
    B_k X k - 1 ≤ B X (cellArc X k α) := by
  let d := (chosenArc X k).val
  have hq := (chosenArc X k).property hX |>.2.1
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hqX := (q_le_sqrt hq).trans (Real.sqrt_le_self_iff.mpr (Or.inr hx))
  have hp := SieveRangeLevels.P_pos X
  have hqnonneg : 0 ≤ (d.q : ℝ) := by positivity
  have hmove : (d.q : ℝ) * x X * |α - α_k X k| ≤ 1 := calc
    _ ≤ (d.q : ℝ) * x X * (1 / (P X : ℝ)) :=
      mul_le_mul_of_nonneg_left (cell_distance hα) (by unfold x; positivity)
    _ = ((d.q : ℝ) * x X) / (P X : ℝ) := by ring
    _ ≤ _ := (div_le_iff₀ hp).2 (by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right hqX (zero_le_one.trans hx)).trans
        (by nlinarith only [grid_size X, sq_nonneg (x X)]))
  have habs : |d.β| ≤ |d.β + (α - α_k X k)| + |α - α_k X k| := by
    simpa only [add_sub_cancel_right, abs_sub_comm α (α_k X k), sub_zero] using
      (abs_sub (d.β + (α - α_k X k)) (α - α_k X k))
  have hh := mul_le_mul_of_nonneg_left habs (mul_nonneg hqnonneg (zero_le_one.trans hx))
  change (d.q : ℝ) * (1 + x X * |d.β|) - 1 ≤
    (d.q : ℝ) * (1 + x X * |d.β + (α - α_k X k)|)
  linear_combination hmove + hh

theorem continuous_ahat (A : Finset ℕ) : Continuous (srAhat A) := by
  unfold srAhat
  refine continuous_finsetSum _ fun n _ => ?_
  unfold e
  fun_prop

theorem measurable_grid_spectrum (X : ℕ) (A : Finset ℕ) (level R : ℝ) :
    MeasurableSet (DS5Plan.spectrum X A level R (gridArc X)) := by
  have heq : DS5Plan.spectrum X A level R (gridArc X) =
      ⋃ k ∈ grid (P X), cell X k ∩
        {α : ℝ | level * srEta X * m A ≤ ‖srAhat A α‖} ∩
        {α : ℝ | R ≤ B X (cellArc X k α)} := by
    ext α
    simp only [DS5Plan.spectrum, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hα, hs, hb⟩
      obtain ⟨hk, hc⟩ := cellIndex_mem hα
      exact ⟨cellIndex X α, hk, ⟨hc, hs⟩, by rwa [← gridArc_eq hc]⟩
    · rintro ⟨k, hk, ⟨hc, hs⟩, hb⟩
      exact ⟨cell_subset hk hc, hs, by rwa [gridArc_eq hc]⟩
  rw [heq]
  refine MeasurableSet.biUnion (grid (P X)).finite_toSet.countable fun k _ => ?_
  refine (measurableSet_Ico.inter (measurableSet_le measurable_const
    (continuous_ahat A).norm.measurable)).inter (measurableSet_le measurable_const ?_)
  unfold B cellArc
  dsimp only
  fun_prop

end

end Goldbach.DoubleSieve5TypeI2Grid
