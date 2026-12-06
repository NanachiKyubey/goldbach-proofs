import Goldbach.DoubleSieve5Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical ContDiff

noncomputable section

/-- A smooth inward cutoff for a real interval, at a fixed boundary width. -/
def inwardCut (δ lo hi t : ℝ) : ℝ :=
  Real.smoothTransition ((t - lo) / δ) * Real.smoothTransition ((hi - t) / δ)

theorem inwardCut_nonneg (δ lo hi t : ℝ) : 0 ≤ inwardCut δ lo hi t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem inwardCut_le_one (δ lo hi t : ℝ) : inwardCut δ lo hi t ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)

theorem inwardCut_contDiff (δ lo hi : ℝ) : ContDiff ℝ ∞ (inwardCut δ lo hi) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem inwardCut_eq_zero {δ lo hi t : ℝ} (hδ : 0 < δ) (ht : t ≤ lo ∨ hi ≤ t) :
    inwardCut δ lo hi t = 0 := by
  unfold inwardCut
  rcases ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le), mul_zero]

theorem inwardCut_eq_one {δ lo hi t : ℝ} (hδ : 0 < δ) (hl : lo + δ ≤ t) (hh : t ≤ hi - δ) :
    inwardCut δ lo hi t = 1 := by
  have h₁ : 1 ≤ (t - lo) / δ := (one_le_div hδ).2 (by linarith only [hl])
  have h₂ : 1 ≤ (hi - t) / δ := (one_le_div hδ).2 (by linarith only [hh])
  unfold inwardCut
  rw [Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂, one_mul]

def boundaryStrip (N : ℕ) (lo hi δ : ℝ) : Finset ℕ :=
  (Icc 1 N).filter fun n : ℕ =>
    (n : ℝ) ∈ Set.Icc lo (lo + δ) ∨ (n : ℝ) ∈ Set.Icc (hi - δ) hi

theorem inwardCut_eq_one_off_strip {N n : ℕ} {δ lo hi : ℝ}
    (hδ : 0 < δ) (hn : n ∈ Icc 1 N) (hlo : lo ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ hi)
    (h : n ∉ boundaryStrip N lo hi δ) : inwardCut δ lo hi n = 1 := by
  apply inwardCut_eq_one hδ
  · apply le_of_not_gt
    intro ht
    exact h (Finset.mem_filter.mpr ⟨hn, Or.inl ⟨hlo, ht.le⟩⟩)
  · apply le_of_not_gt
    intro ht
    exact h (Finset.mem_filter.mpr ⟨hn, Or.inr ⟨ht.le, hhi⟩⟩)

theorem card_natPoints_interval_le {a b : ℝ} {S : Finset ℕ} (hab : a ≤ b)
    (hS : ∀ n ∈ S, (n : ℝ) ∈ Set.Icc a b) : (S.card : ℝ) ≤ b - a + 1 := by
  by_cases h : S.Nonempty
  · let u := S.min' h
    let v := S.max' h
    have hu := hS u (Finset.min'_mem S h)
    have hv := hS v (Finset.max'_mem S h)
    have huv : u ≤ v := Finset.min'_le_max' S h
    have hsub : S ⊆ Icc u v := fun n hn =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
    calc
      _ ≤ ((Icc u v).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (v : ℝ) - u + 1 := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega : u ≤ v + 1), Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ _ := by linarith only [hu.1, hv.2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    linarith only [hab]

theorem boundaryStrip_card_le (N : ℕ) (lo hi δ : ℝ) (hδ : 0 ≤ δ) :
    ((boundaryStrip N lo hi δ).card : ℝ) ≤ 2 * (δ + 1) := by
  let L₀ := (Icc 1 N).filter fun n : ℕ => (n : ℝ) ∈ Set.Icc lo (lo + δ)
  let H₀ := (Icc 1 N).filter fun n : ℕ => (n : ℝ) ∈ Set.Icc (hi - δ) hi
  have h : boundaryStrip N lo hi δ = L₀ ∪ H₀ := by
    ext n
    simp only [boundaryStrip, L₀, H₀, Finset.mem_filter, Finset.mem_union]
    tauto
  have hl : (L₀.card : ℝ) ≤ δ + 1 := by
    have h := card_natPoints_interval_le (show lo ≤ lo + δ by linarith only [hδ])
      (S := L₀) (fun n hn => (Finset.mem_filter.mp hn).2)
    linarith only [h]
  have hh : (H₀.card : ℝ) ≤ δ + 1 := by
    have h := card_natPoints_interval_le (show hi - δ ≤ hi by linarith only [hδ])
      (S := H₀) (fun n hn => (Finset.mem_filter.mp hn).2)
    linarith only [h]
  rw [h]
  have hcount : ((L₀ ∪ H₀).card : ℝ) ≤ (L₀.card : ℝ) + H₀.card := by
    exact_mod_cast Finset.card_union_le L₀ H₀
  linarith only [hcount, hl, hh]

/-- The coefficients of an increasing sequence when written as a sum
of lower-threshold indicators. -/
def lowerIncrement (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | i + 1 => f (i + 1) - f i

theorem lowerIncrement_nonneg (f : ℕ → ℝ) (hf : Monotone f) (h₀ : 0 ≤ f 0) (n : ℕ) :
    0 ≤ lowerIncrement f n := by
  cases n with
  | zero => exact h₀
  | succ n => exact sub_nonneg.mpr (hf (Nat.le_succ n))

theorem sum_lowerIncrement (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), lowerIncrement f i) = f n := by
  induction n with
  | zero => simp [lowerIncrement]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [lowerIncrement]

theorem increasing_cut_expansion (f : ℕ → ℝ) {n N : ℕ} (hn : n ≤ N) :
    (∑ i ∈ range (N + 1), if i ≤ n then lowerIncrement f i else 0) = f n := by
  rw [← Finset.sum_filter]
  have he : ((range (N + 1)).filter (fun i => i ≤ n)) = range (n + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [he, sum_lowerIncrement]

theorem decreasing_cut_expansion (f : ℕ → ℝ) {n N : ℕ} (hn : n ≤ N) :
    (∑ i ∈ range (N + 1), if n ≤ N - i then lowerIncrement (fun j => f (N - j)) i else 0) = f n := by
  calc
    _ = ∑ i ∈ range (N + 1),
        if i ≤ N - n then lowerIncrement (fun j => f (N - j)) i else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have he : n ≤ N - i ↔ i ≤ N - n := by omega
      simp [he]
    _ = _ := by
      rw [increasing_cut_expansion (fun j => f (N - j)) (Nat.sub_le ..), Nat.sub_sub_self hn]

end

end Goldbach.DoubleSieve5TypeI2Shell
