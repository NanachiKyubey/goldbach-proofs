import GBLinnikE2WindowBudget
import Mathlib.Algebra.Order.Floor.Semiring

open Real MeasureTheory Set Finset
noncomputable section
namespace GBLinnikE2WindowCover
open GBLinnikE2WindowBudget GBLinnikE2Mass

theorem cover_bound {b U D : ℝ} (hb : 1≤b) (hU : 60≤U) (hUb : U≤exp b)
    (hUb' : exp b≤1.01*U) (f : ℝ → ℝ) (hf : ∀ t, 0≤f t)
    (hi : IntervalIntegrable f volume 1 (max b 2))
    (hWin : ∀ a, 1≤a → a ≤ max 1 (b-1) → (∫ t in a..a+1, f t) ≤ 14*D^2*exp a/mass (exp a)) :
    (∫ t in 1..b, f t) ≤ 22.5*U*D^2 := by
  let n : ℕ := ⌊b-1⌋₊
  let A (i : ℕ) : ℝ := b-(i:ℝ)
  have hn : (n:ℝ)≤b-1 := Nat.floor_le (by linarith)
  have hn' : b-1 < (n:ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_of_floor_lt (Nat.lt_succ_self n) :
      b-1 < ((n+1:ℕ):ℝ))
  have hn1 : 1 ≤ A n := by unfold A; linarith
  have hn2 : A n ≤ 2 := by unfold A; linarith
  have hn3 : A n ≤ b := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hSub (x y : ℝ) (hx : 1≤x) (hxy : x≤y) (hy : y≤max b 2) :
      IntervalIntegrable f volume x y := by
    apply hi.mono_set
    rw [Set.uIcc_of_le hxy,Set.uIcc_of_le (by linarith [le_max_right b 2])]
    exact Icc_subset_Icc hx hy
  have hAdj (i : ℕ) (hi' : i<n) : IntervalIntegrable f volume (A i) (A (i+1)) := by
    have he : A (i+1) ≤ A i := by unfold A; push_cast; linarith
    apply (hSub _ _ _ he _).symm
    · have hr : (i:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt hi'
      unfold A; push_cast; linarith
    · unfold A
      exact (sub_le_self _ (Nat.cast_nonneg i)).trans (le_max_left ..)
  have hSum0 := intervalIntegral.sum_integral_adjacent_intervals (a := A) hAdj
  have hSum :
      (∑ i ∈ Finset.range n, ∫ t in A (i+1)..A i, f t) = ∫ t in A n..b, f t := by
    have h0 : A 0 = b := by unfold A; simp
    have hh (i : ℕ) : (∫ t in A (i+1)..A i, f t) = -(∫ t in A i..A (i+1), f t) :=
      intervalIntegral.integral_symm _ _
    simp_rw [hh,Finset.sum_neg_distrib]
    rw [hSum0,h0,intervalIntegral.integral_symm,neg_neg]
  have hRem : (∫ t in 1..A n, f t) ≤ ∫ t in (1:ℝ)..2, f t :=
    intervalIntegral.integral_mono_interval le_rfl hn1 hn2
      (Filter.Eventually.of_forall hf) (hSub 1 2 le_rfl (by norm_num) (le_max_right ..))
  have hRemB : (∫ t in 1..A n, f t) ≤ 14*D^2*(exp 1/mass (exp 1)) := by
    apply hRem.trans
    have hh := hWin 1 le_rfl (le_max_left ..)
    norm_num only [one_add_one_eq_two] at hh
    convert hh using 1 <;> ring
  have hWinB : (∑ i ∈ Finset.range n, ∫ t in A (i+1)..A i, f t) ≤
      ∑ i ∈ Finset.range n, 14*D^2*weight b i := by
    apply Finset.sum_le_sum
    intro i hi'
    have he : A (i+1)+1=A i := by unfold A; push_cast; ring
    have hr : (i:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi')
    have hL : 1≤A (i+1) := by unfold A; push_cast; linarith
    have hB : A (i+1) ≤ b-1 := by
      have hPos : 0≤(i:ℝ) := Nat.cast_nonneg _
      unfold A
      push_cast
      linarith
    have hh := hWin _ hL (hB.trans (le_max_right ..))
    rw [he] at hh
    have hP : A (i+1)= b-((i:ℝ)+1) := by unfold A; push_cast; ring
    rw [hP] at hh ⊢
    unfold weight
    convert hh using 1 <;> ring
  rw [hSum, ←Finset.mul_sum] at hWinB
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hSub _ _ le_rfl hn1 (hn3.trans (le_max_left ..)))
    (hSub _ _ hn1 hn3 (le_max_left ..))]
  have hW := total_windows n (hU.trans hUb) (by linarith) hU hUb'
  have hFin := mul_le_mul_of_nonneg_right hW (sq_nonneg D)
  nlinarith only [hRemB,hWinB,hFin]

lemma cover_integrable {b : ℝ} (hb : 1≤b) (f : ℝ → ℝ)
    (h : ∀ a, 1≤a → a≤max 1 (b-1) → IntervalIntegrable f volume a (a+1)) :
    IntervalIntegrable f volume 1 (max b 2) := by
  have hHead : IntervalIntegrable f volume 1 2 := by
    simpa only [one_add_one_eq_two] using h 1 le_rfl (le_max_left ..)
  by_cases hb₂ : b ≤ 2
  · rwa [max_eq_right hb₂]
  rw [max_eq_left (le_of_not_ge hb₂)]
  let n : ℕ := ⌊b-1⌋₊
  let A (i : ℕ) : ℝ := b-(i:ℝ)
  have hn : (n:ℝ)≤b-1 := Nat.floor_le (by linarith)
  have hn' : b-1 < (n:ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_of_floor_lt (Nat.lt_succ_self n) :
      b-1 < ((n+1:ℕ):ℝ))
  have hEnd₁ : 1 ≤ A n := by unfold A; linarith
  have hEnd₂ : A n ≤ 2 := by unfold A; linarith
  have hHead' : IntervalIntegrable f volume 1 (A n) := by
    apply hHead.mono_set
    rw [Set.uIcc_of_le hEnd₁,Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)]
    exact Icc_subset_Icc le_rfl hEnd₂
  have hPart : IntervalIntegrable f volume (A n) b := by
    have hStep (i : ℕ) (hi : i<n) : IntervalIntegrable f volume (A i) (A (i+1)) := by
      have hE : A (i+1)+1=A i := by unfold A; push_cast; ring
      have hL : 1≤A (i+1) := by
        have hr : (i:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt hi
        unfold A; push_cast; linarith
      have hB : A (i+1)≤b-1 := by
        have hp : 0≤(i:ℝ) := Nat.cast_nonneg _
        unfold A; push_cast; linarith
      have ht := h _ hL (hB.trans (le_max_right ..))
      rw [hE] at ht
      exact ht.symm
    have hg : IntervalIntegrable f volume (A 0) (A n) :=
      IntervalIntegrable.trans_iterate hStep
    simpa [A] using hg.symm
  exact hHead'.trans hPart

theorem cover_bound_local {b U D : ℝ} (hb : 1≤b) (hU : 60≤U) (hUb : U≤exp b)
    (hUb' : exp b≤1.01*U) (f : ℝ → ℝ) (hf : ∀ t, 0≤f t)
    (hWin : ∀ a, 1≤a → a ≤ max 1 (b-1) →
      IntervalIntegrable f volume a (a+1) ∧
      (∫ t in a..a+1, f t) ≤ 14*D^2*exp a/mass (exp a)) :
    (∫ t in 1..b, f t) ≤ 22.5*U*D^2 :=
  cover_bound hb hU hUb hUb' f hf
    (cover_integrable hb f (fun a ha hA => (hWin a ha hA).1))
    (fun a ha hA => (hWin a ha hA).2)

#print axioms cover_bound
end GBLinnikE2WindowCover
