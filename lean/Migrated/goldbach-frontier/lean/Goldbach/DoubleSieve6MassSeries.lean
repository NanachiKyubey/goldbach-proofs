import Goldbach.DoubleSieve6MassTail

/-! From the coefficient recurrence to a uniform bound on the Taylor tail. -/

namespace Goldbach.DS6.Finite

open Finset
open scoped Classical

noncomputable section

private theorem hasSum_tuple_geometric {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, |z i| < 1) :
    HasSum (fun e : Fin k → ℕ => ∏ i, z i ^ e i) (∏ i, (1 - z i)⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let f (m : ℕ) := z 0 ^ m
    let g (e : Fin k → ℕ) := ∏ i, z i.succ ^ e i
    have hf : HasSum f (1 - z 0)⁻¹ := hasSum_geometric_of_abs_lt_one (hz 0)
    have hg : HasSum g (∏ i : Fin k, (1 - z i.succ)⁻¹) := ih (fun i => z i.succ) fun i => hz i.succ
    have hf' : Summable fun m => ‖f m‖ := by
      simpa only [f, Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg _) (hz 0)
    have hg' : Summable fun e => ‖g e‖ := by
      simpa only [g, Real.norm_eq_abs, abs_prod, abs_pow] using (ih (fun i => |z i.succ|) (fun i => by simpa using hz i.succ)).summable
    have h := (summable_mul_of_summable_norm hf' hg').hasSum
    rw [← tsum_mul_tsum_of_summable_norm hf' hg', hf.tsum_eq, hg.tsum_eq] at h
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).hasSum_iff.mp
    simpa [Function.comp_def, Fin.prod_univ_succ, f, g] using h

/-- The product of geometric series, grouped by total degree. -/
theorem hasSum_homogeneous {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, |z i| < 1) :
    HasSum (homogeneous z) (∏ i, (1 - z i)⁻¹) := by
  let eqv := Nat.sigmaAntidiagonalTupleEquivTuple k
  have h := eqv.hasSum_iff.mpr (hasSum_tuple_geometric z hz)
  refine h.sigma fun n => ?_
  have hf := hasSum_fintype (fun e : Nat.antidiagonalTuple k n => ∏ i, z i ^ e.1 i)
    (SummationFilter.unconditional _)
  change HasSum _ (∑ e ∈ (Nat.antidiagonalTuple k n).attach, (fun e : Fin k → ℕ => ∏ i, z i ^ e i) e.1) at hf
  have he := Finset.sum_attach (Nat.antidiagonalTuple k n) (fun e : Fin k → ℕ => ∏ i, z i ^ e i)
  change HasSum (fun e : Nat.antidiagonalTuple k n => ∏ i, z i ^ e.1 i) (homogeneous z n)
  exact Eq.mp (congrArg (HasSum (fun e : Nat.antidiagonalTuple k n => ∏ i, z i ^ e.1 i)) he) hf

private theorem ratio_mono {k r s : ℕ} (hk : 1 ≤ k) (hrs : r ≤ s) {q : ℝ} (hq : 0 ≤ q) :
    ((s : ℝ) + k) * q / (s + 1) ≤ ((r : ℝ) + k) * q / (r + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsR : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hh : ((s : ℝ) + k) * (r + 1) ≤ ((r : ℝ) + k) * (s + 1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsR) (sub_nonneg.mpr hkR)]
  simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hh hq

private theorem homogeneous_tail_bound {k r : ℕ} (hk : 1 ≤ k) {q : Fin k → ℝ} {qMax : ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ qMax) (hmax : 0 ≤ qMax) (j : ℕ) :
    homogeneous q (j + r) ≤ homogeneous q r * (((r : ℝ) + k) * qMax / (r + 1)) ^ j := by
  let ratio := ((r : ℝ) + k) * qMax / (r + 1)
  have hratio : 0 ≤ ratio := by dsimp [ratio]; positivity
  have hnonneg (n : ℕ) : 0 ≤ homogeneous q n :=
    sum_nonneg fun _ _ => prod_nonneg fun i _ => pow_nonneg (hq i).1 _
  change _ ≤ homogeneous q r * ratio ^ j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + r = (j + r) + 1 by omega, pow_succ, ← mul_assoc]
    calc
      _ ≤ (((((j + r : ℕ) : ℝ) + k) * qMax / ((j + r : ℕ) + 1))) * homogeneous q (j + r) := homogeneous_step hq _
      _ ≤ ratio * homogeneous q (j + r) := mul_le_mul_of_nonneg_right (ratio_mono hk (by omega) hmax) (hnonneg _)
      _ ≤ _ := by rw [mul_comm ratio]; exact mul_le_mul_of_nonneg_right ih hratio

/-- Truncating the product at total degree `r-1` costs at most the first
omitted homogeneous coefficient over one minus the geometric ratio. -/
theorem reciprocal_tail {k r : ℕ} (hk : 1 ≤ k) {z q : Fin k → ℝ} {qMax : ℝ}
    (h : ∀ i, |z i| ≤ q i ∧ q i ≤ qMax) (hmax : 0 ≤ qMax) (hq1 : qMax < 1)
    (hgap : ((r : ℝ) + k) * qMax / (r + 1) < 1) :
    |(∏ i, (1 - z i)⁻¹) - ∑ j ∈ range r, homogeneous z j| ≤
      homogeneous q r / (1 - ((r : ℝ) + k) * qMax / (r + 1)) := by
  let ratio := ((r : ℝ) + k) * qMax / (r + 1)
  have hratio : 0 ≤ ratio := by dsimp [ratio]; positivity
  have hz (i : Fin k) : |z i| < 1 := ((h i).1.trans (h i).2).trans_lt hq1
  have hs := hasSum_homogeneous z hz
  have hnonneg : 0 ≤ homogeneous q r := sum_nonneg fun _ _ =>
    prod_nonneg fun i _ => pow_nonneg ((abs_nonneg _).trans (h i).1) _
  have hmaj (j : ℕ) : |homogeneous z (j + r)| ≤ homogeneous q r * ratio ^ j :=
    (abs_homogeneous_le (fun i => (h i).1) _).trans
      (homogeneous_tail_bound hk (fun i => ⟨(abs_nonneg _).trans (h i).1, (h i).2⟩) hmax j)
  have hgeo := (hasSum_geometric_of_lt_one hratio hgap).mul_left (homogeneous q r)
  have hnorm : Summable fun j => ‖homogeneous z (j + r)‖ :=
    hgeo.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by simpa only [Real.norm_eq_abs] using hmaj j)
  have heq : (∏ i, (1 - z i)⁻¹) - ∑ j ∈ range r, homogeneous z j = ∑' j, homogeneous z (j + r) := by
    rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add r, add_sub_cancel_left]
  rw [heq]
  calc
    _ ≤ ∑' j, ‖homogeneous z (j + r)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j, homogeneous q r * ratio ^ j := hnorm.tsum_le_tsum (fun j => by simpa only [Real.norm_eq_abs] using hmaj j) hgeo.summable
    _ = _ := by rw [hgeo.tsum_eq, div_eq_mul_inv]

end
end Goldbach.DS6.Finite
