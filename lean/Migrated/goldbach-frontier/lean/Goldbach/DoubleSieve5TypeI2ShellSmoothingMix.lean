import Goldbach.DoubleSieve5TypeI2ShellSmoothingWeights
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

/-- The twists only depend on the short scale and its coefficients. -/
def shortClosure (family : ℕ → Set TwoSmoothBox) (X : ℕ) : Set TwoSmoothBox :=
  {b | ∃ b₀ ∈ family X, b.short = b₀.short ∧ b.c = b₀.c}

theorem hasMaskedTwists_shortClosure {family : ℕ → Set TwoSmoothBox}
    (hf : HasMaskedTwists family) : HasMaskedTwists (shortClosure family) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := hf ε hε
  refine ⟨C, hC, fun X b hX hb => ?_⟩
  obtain ⟨b₀, hb₀, hs, hc⟩ := hb
  rw [hs, hc]
  exact h X b₀ hX hb₀

abbrev CutKeys (X : ℕ) := Fin 6 → Fin (Y X + 1)

private def cutInterval (N : ℕ) (i j : Fin (N + 1)) : Set ℝ :=
  Set.Ioc ((i.val : ℝ) - 1) ((N - j.val : ℕ) : ℝ)

def clippedBox (X : ℕ) (b : TwoSmoothBox) (k : CutKeys X) : TwoSmoothBox :=
  { b with
    vCut := b.vCut ∩ cutInterval (Y X) (k 0) (k 1)
    wCut := b.wCut ∩ cutInterval (Y X) (k 2) (k 3)
    productCut := b.productCut ∩ cutInterval (Y X) (k 4) (k 5) }

private theorem ioc_inter_ioc (a b c d : ℝ) :
    Set.Ioc a b ∩ Set.Ioc c d = Set.Ioc (max a c) (min b d) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
  tauto

theorem fixedBox_clipped {X : ℕ} {K : ℝ} {b : TwoSmoothBox} (hb : FixedBox X b K) (k : CutKeys X) :
    FixedBox X (clippedBox X b k) K := by
  obtain ⟨hs, hl, hr, hlow, hhigh, hn, ⟨l₁, u₁, hv⟩, ⟨l₂, u₂, hw⟩, l₃, u₃, hlo, hhi, hp⟩ := hb
  refine ⟨hs, hl, hr, hlow, hhigh, hn, ?_, ?_, ?_⟩
  · simp only [clippedBox, hv, cutInterval, ioc_inter_ioc]
    exact ⟨_, _, rfl⟩
  · simp only [clippedBox, hw, cutInterval, ioc_inter_ioc]
    exact ⟨_, _, rfl⟩
  · simp only [clippedBox, hp, cutInterval, ioc_inter_ioc]
    exact ⟨_, _, hlo.trans (le_max_left _ _), (min_le_left _ _).trans hhi, rfl⟩

def cutArguments (X v w p : ℕ) : Fin 6 → ℕ := ![v, Y X - v, w, Y X - w, p, Y X - p]

def cutMixWeight (X : ℕ) (g : Fin 6 → ℕ → ℝ) (k : CutKeys X) : ℝ :=
  ∏ j : Fin 6, lowerIncrement (g j) (k j).val

theorem cutMixWeight_nonneg {X : ℕ} {g : Fin 6 → ℕ → ℝ} (hg : ∀ j, Monotone (g j))
    (h₀ : ∀ j, 0 ≤ g j 0) (k : CutKeys X) : 0 ≤ cutMixWeight X g k :=
  Finset.prod_nonneg fun j _ => lowerIncrement_nonneg (g j) (hg j) (h₀ j) (k j).val

theorem sum_cutMixWeight_le {X : ℕ} {g : Fin 6 → ℕ → ℝ}
    (h : ∀ j, g j (Y X) ∈ Set.Icc (0 : ℝ) 1) :
    (∑ k : CutKeys X, cutMixWeight X g k) ≤ 1 := by
  unfold cutMixWeight
  rw [← Fintype.prod_sum (fun (j : Fin 6) (i : Fin (Y X + 1)) => lowerIncrement (g j) i.val)]
  simp_rw [Fin.sum_univ_eq_sum_range, sum_lowerIncrement]
  exact Finset.prod_le_one (fun j _ => (h j).1) (fun j _ => (h j).2)

private theorem cutMixWeight_sum {X v w p : ℕ} (g : Fin 6 → ℕ → ℝ)
    (hv : v ≤ Y X) (hw : w ≤ Y X) (hp : p ≤ Y X) :
    (∑ k : CutKeys X, if ∀ j : Fin 6, (k j).val ≤ cutArguments X v w p j then cutMixWeight X g k else 0) =
      ∏ j : Fin 6, g j (cutArguments X v w p j) := by
  have hprod (k : CutKeys X) : (if ∀ j : Fin 6, (k j).val ≤ cutArguments X v w p j then cutMixWeight X g k else 0) =
      ∏ j : Fin 6, if (k j).val ≤ cutArguments X v w p j then lowerIncrement (g j) (k j).val else 0 := by
    split_ifs with h
    · exact Finset.prod_congr rfl fun j _ => (if_pos (h j)).symm
    · obtain ⟨j, hj⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (j : Fin 6) (i : Fin (Y X + 1)) =>
    if i.val ≤ cutArguments X v w p j then lowerIncrement (g j) i.val else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    if i ≤ cutArguments X v w p j then lowerIncrement (g j) i else 0)]
  apply increasing_cut_expansion
  fin_cases j <;> simp [cutArguments, hv, hw, hp]

private theorem mem_cutInterval {N n : ℕ} {i j : Fin (N + 1)} (hn : n ≤ N) :
    (n : ℝ) ∈ cutInterval N i j ↔ i.val ≤ n ∧ j.val ≤ N - n := by
  change ((i.val : ℝ) - 1 < (n : ℝ) ∧ (n : ℝ) ≤ (N - j.val : ℕ)) ↔ _
  have he : (i.val : ℝ) - 1 < (n : ℝ) ↔ i.val ≤ n := by
    rw [sub_lt_iff_lt_add]
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by simp, Nat.cast_lt]
    omega
  rw [he, Nat.cast_le]
  have hj := j.isLt
  omega

private theorem cut_key_test {X v w p : ℕ} (k : CutKeys X) (hv : v ≤ Y X)
    (hw : w ≤ Y X) (hp : p ≤ Y X) :
    ((v : ℝ) ∈ cutInterval (Y X) (k 0) (k 1) ∧ (w : ℝ) ∈ cutInterval (Y X) (k 2) (k 3) ∧
      (p : ℝ) ∈ cutInterval (Y X) (k 4) (k 5)) ↔
      ∀ j : Fin 6, (k j).val ≤ cutArguments X v w p j := by
  rw [mem_cutInterval hv, mem_cutInterval hw, mem_cutInterval hp]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩, h₄, h₅⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩, h 4, h 5⟩

def cutWeightedBox (X : ℕ) (b : TwoSmoothBox) (g : Fin 6 → ℕ → ℝ)
    (mask : ℕ → ℕ → ℕ → Prop) (α : ℝ) : ℂ :=
  ∑ n ∈ dyad X b.short, ∑ v ∈ dyad X b.left, ∑ w ∈ dyad X b.right,
    if (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
      ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X ∧ mask n v w then
        ((∏ j : Fin 6, g j (cutArguments X v w (n * v * w) j) : ℝ) : ℂ) *
          (b.c n * smooth b.leftLog v * smooth b.rightLog w * e ((n * v * w : ℕ) * α))
    else 0

/-- At the integer inputs the smooth inward factors are a finite weighted
sum of sharp boxes. This identity also holds under each divisor mask. -/
theorem cutWeightedBox_eq_mix (X : ℕ) (b : TwoSmoothBox) (g : Fin 6 → ℕ → ℝ)
    (mask : ℕ → ℕ → ℕ → Prop) (α : ℝ) :
    cutWeightedBox X b g mask α =
      ∑ k : CutKeys X, (cutMixWeight X g k : ℂ) * boxSumWith X (clippedBox X b k) mask α := by
  unfold cutWeightedBox boxSumWith
  have hs (k : CutKeys X) : (clippedBox X b k).short = b.short := rfl
  have hv (k : CutKeys X) : (clippedBox X b k).left = b.left := rfl
  have hw (k : CutKeys X) : (clippedBox X b k).right = b.right := rfl
  simp only [hs, hv, hw, Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (CutKeys X))) (t := dyad X b.short)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset (CutKeys X))) (t := dyad X b.left)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_comm (s := (univ : Finset (CutKeys X))) (t := dyad X b.right)]
  refine Finset.sum_congr rfl fun w hw => ?_
  let p := n * v * w
  let P := (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
    (p : ℝ) ∈ b.productCut ∧ p ≤ Y X ∧ mask n v w
  let a := b.c n * smooth b.leftLog v * smooth b.rightLog w * e ((p : ℝ) * α)
  have hb (k : CutKeys X) :
      ((n : ℝ) ∈ (clippedBox X b k).nCut ∧ (v : ℝ) ∈ (clippedBox X b k).vCut ∧
        (w : ℝ) ∈ (clippedBox X b k).wCut ∧
        (p : ℝ) ∈ (clippedBox X b k).productCut ∧ p ≤ Y X ∧ mask n v w) ↔
          P ∧ ((v : ℝ) ∈ cutInterval (Y X) (k 0) (k 1) ∧
            (w : ℝ) ∈ cutInterval (Y X) (k 2) (k 3) ∧ (p : ℝ) ∈ cutInterval (Y X) (k 4) (k 5)) := by
    simp only [P, clippedBox, Set.mem_inter_iff]
    tauto
  change (if P then ((∏ j : Fin 6, g j (cutArguments X v w p j) : ℝ) : ℂ) * a else 0) = _
  by_cases h : P
  · have hvY := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
    have hwY := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).2
    have hp : p ≤ Y X := h.2.2.2.2.1
    have he := cutMixWeight_sum g hvY hwY hp
    rw [if_pos h, ← he, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases ht : ∀ j : Fin 6, (k j).val ≤ cutArguments X v w p j
    · have hclip := (hb k).2 ⟨h, (cut_key_test k hvY hwY hp).2 ht⟩
      rw [if_pos ht, if_pos hclip]
      rfl
    · have hclip : ¬ _ := fun hk => ht ((cut_key_test k hvY hwY hp).1 ((hb k).1 hk).2)
      rw [if_neg ht, if_neg hclip, Complex.ofReal_zero, zero_mul, mul_zero]
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hclip : ¬ _ := fun hk => h ((hb k).1 hk).1
    rw [if_neg hclip, mul_zero]

end

end Goldbach.DoubleSieve5TypeI2Shell
